import Poincare.NativeAnchoredClosure
import Poincare.Move41GlobalRegionDecomposition
import Mathlib.Tactic

namespace Poincare.NativeResidual

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

/-- Every genuine edge of the tetrahedron
    is unresolved in the specified closure. -/
def FullResidual
    (C : Finset Nat → Prop)
    (t : Tet) : Prop :=
  ∀ x ∈ t.verts, ∀ y ∈ t.verts,
    x ≠ y → ¬ C (edge x y)

/-- Native count of fully residual tetrahedra. -/
noncomputable def junctionCount
    (C : Finset Nat → Prop)
    (L : List Tet) : Nat := by
  classical
  exact (L.filter fun t => FullResidual C t).length

theorem fullResidual_sameTet
    (C : Finset Nat → Prop)
    {t u : Tet}
    (h : SameTetVertices t u) :
    FullResidual C t ↔ FullResidual C u := by
  constructor
  · intro hf x hx y hy hxy
    exact hf x ((h x).mpr hx)
      y ((h y).mpr hy) hxy
  · intro hf x hx y hy hxy
    exact hf x ((h x).mp hx)
      y ((h y).mp hy) hxy

private theorem full_six
    (C : Finset Nat → Prop)
    (a b c d : Nat)
    (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    FullResidual C (⟨a,b,c,d⟩ : Tet) ↔
      ¬ C (edge a b) ∧
      ¬ C (edge a c) ∧
      ¬ C (edge a d) ∧
      ¬ C (edge b c) ∧
      ¬ C (edge b d) ∧
      ¬ C (edge c d) := by
  constructor
  · intro h
    exact ⟨
      h a (by simp [Tet.verts])
        b (by simp [Tet.verts]) hab,
      h a (by simp [Tet.verts])
        c (by simp [Tet.verts]) hac,
      h a (by simp [Tet.verts])
        d (by simp [Tet.verts]) had,
      h b (by simp [Tet.verts])
        c (by simp [Tet.verts]) hbc,
      h b (by simp [Tet.verts])
        d (by simp [Tet.verts]) hbd,
      h c (by simp [Tet.verts])
        d (by simp [Tet.verts]) hcd⟩
  · intro h x hx y hy hxy
    simp [Tet.verts] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      simp_all [edge_comm]

private theorem junctionCount_congr
    (C D : Finset Nat → Prop)
    (L : List Tet)
    (h : ∀ t ∈ L,
      FullResidual C t ↔ FullResidual D t) :
    junctionCount C L = junctionCount D L := by
  classical
  induction L with
  | nil => simp [junctionCount]
  | cons t L ih =>
    have ht := h t (by simp)
    have htail := ih
      (fun u hu => h u (by simp [hu]))
    by_cases hp : FullResidual C t
    · have hq := ht.mp hp
      simp [junctionCount,hp,hq] at htail ⊢
      omega
    · have hq : ¬ FullResidual D t :=
        fun hh => hp (ht.mpr hh)
      simp [junctionCount,hp,hq] at htail ⊢
      exact htail

/-- Exact native count decomposition for a legal
    four-to-one patch, insensitive to source ordering. -/
theorem junctionCount_move41_split
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    (C : Finset Nat → Prop) :
    junctionCount C K.tets =
      junctionCount C (s.unchangedTets K) +
      junctionCount C s.sourceTets := by
  classical

  let p : Tet → Prop := FullResidual C

  have hinvariant :
      ∀ t u, SameTetVertices t u →
        (p t ↔ p u) := by
    intro t u h
    exact fullResidual_sameTet C h

  have sourceUnique (source : Tet)
      (hs : source ∈ s.sourceTets) :
      ∃! t, t ∈ K.tets ∧
        SameTetVertices t source := by

    have hlen := hl.sourceOccursExactlyOnce source hs

    have hne : K.tets.filter
        (fun t => sameTetVerticesBool t source) ≠ [] := by
      intro he
      simp [he] at hlen

    obtain ⟨t,ht⟩ :=
      List.exists_mem_of_ne_nil _ hne

    have ht' :
        t ∈ K.tets ∧ SameTetVertices t source := by
      simpa [sameTetVerticesBool_eq_true_iff] using ht

    exact hl.closedCore.existsUnique_sameTetVertices
      ⟨t,ht'.1,ht'.2⟩

  have hp := hl.sourcePairwiseDistinct
  simp [Move41Site.sourceTets] at hp

  have hu0 := sourceUnique s.sourceTet₀
    (by simp [Move41Site.sourceTets])

  have hu1 := sourceUnique s.sourceTet₁
    (by simp [Move41Site.sourceTets])

  have hu2 := sourceUnique s.sourceTet₂
    (by simp [Move41Site.sourceTets])

  have hu3 := sourceUnique s.sourceTet₃
    (by simp [Move41Site.sourceTets])

  have hu1' :=
    existsUnique_sameTetVertices_eraseFirstSameTet_of_not_same
      hu1 (fun h => hp.1.1 (sameTetVertices_symm h))

  have hu2' :=
    existsUnique_sameTetVertices_eraseFirstSameTet_of_not_same
      hu2 (fun h => hp.1.2.1 (sameTetVertices_symm h))

  have hu2'' :=
    existsUnique_sameTetVertices_eraseFirstSameTet_of_not_same
      hu2' (fun h => hp.2.1.1 (sameTetVertices_symm h))

  have hu3' :=
    existsUnique_sameTetVertices_eraseFirstSameTet_of_not_same
      hu3 (fun h => hp.1.2.2 (sameTetVertices_symm h))

  have hu3'' :=
    existsUnique_sameTetVertices_eraseFirstSameTet_of_not_same
      hu3' (fun h => hp.2.1.2 (sameTetVertices_symm h))

  have hu3''' :=
    existsUnique_sameTetVertices_eraseFirstSameTet_of_not_same
      hu3'' (fun h => hp.2.2 (sameTetVertices_symm h))

  have eraseStep (source : Tet)
      (L : List Tet)
      (hu : ∃! t, t ∈ L ∧
        SameTetVertices t source) :
      ((eraseFirstSameTet source L).filter p).length +
        (if p source then 1 else 0) =
        (L.filter p).length := by

    by_cases hs : p source
    · simpa [hs] using
        eraseFirstSameTet_filter_length_add_one_eq
          p source L hinvariant
          ⟨hu.choose,hu.choose_spec.1.1,
            hu.choose_spec.1.2⟩ hs
    · simpa [hs] using
        eraseFirstSameTet_filter_length_eq_of_not
          p source L hinvariant hs

  have e0 := eraseStep s.sourceTet₀ K.tets hu0

  have e1 := eraseStep s.sourceTet₁
    (eraseFirstSameTet s.sourceTet₀ K.tets) hu1'

  have e2 := eraseStep s.sourceTet₂
    (eraseFirstSameTet s.sourceTet₁
      (eraseFirstSameTet s.sourceTet₀ K.tets)) hu2''

  have e3 := eraseStep s.sourceTet₃
    (eraseFirstSameTet s.sourceTet₂
      (eraseFirstSameTet s.sourceTet₁
        (eraseFirstSameTet s.sourceTet₀ K.tets))) hu3'''

  change (K.tets.filter p).length =
    ((s.unchangedTets K).filter p).length +
    (s.sourceTets.filter p).length

  by_cases h0 : p s.sourceTet₀ <;>
    by_cases h1 : p s.sourceTet₁ <;>
    by_cases h2 : p s.sourceTet₂ <;>
    by_cases h3 : p s.sourceTet₃ <;>
    simp [Move41Site.unchangedTets,
      Move41Site.sourceTets,h0,h1,h2,h3]
      at e0 e1 e2 e3 ⊢ <;>
    omega

/-- Anchored stabilization preserves the complete
    native junction count. -/
theorem native_anchored_junctionCount_eq
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hS : ∀ f, S f → RepEdge (s.replace K) f) :
    junctionCount
      (Resolved K (fun f =>
        S f ∨ f = edge s.a s.e))
      K.tets =
    junctionCount
      (Resolved (s.replace K) S)
      (s.replace K).tets := by

  classical

  let C := Resolved (s.replace K) S
  let D := Resolved K
    (fun f => S f ∨ f = edge s.a s.e)

  change junctionCount D K.tets =
    junctionCount C (s.replace K).tets

  obtain ⟨hOld,hAnchor,hSpoke⟩ :=
    exact_native_anchored_closure hl S hS

  change D (edge s.a s.e) at hAnchor

  have hd := s.distinct
  simp at hd

  rcases hd with
    ⟨⟨hab,hac,had,hae⟩,
     ⟨hbc,hbd,hbe⟩,
     ⟨hcd,hce⟩,hde⟩

  have hExterior :
      junctionCount D (s.unchangedTets K) =
      junctionCount C (s.unchangedTets K) := by
    apply junctionCount_congr
    intro t ht
    have hno :=
      hl.closedCore.move41Site_unchangedTet_center_not_mem
        s hl ht

    constructor
    · intro hf x hx y hy hxy
      have hxe : x ≠ s.e :=
        fun he => hno (he ▸ hx)
      have hye : y ≠ s.e :=
        fun he => hno (he ▸ hy)
      intro hc
      exact hf x hx y hy hxy
        ((hOld x y hxe hye hxy).mpr hc)
    · intro hf x hx y hy hxy
      have hxe : x ≠ s.e :=
        fun he => hno (he ▸ hx)
      have hye : y ≠ s.e :=
        fun he => hno (he ▸ hy)
      intro hh
      exact hf x hx y hy hxy
        ((hOld x y hxe hye hxy).mp hh)

  have h0 : ¬ FullResidual D s.sourceTet₀ := by
    intro hh
    exact hh s.a
      (by simp [Move41Site.sourceTet₀,Tet.verts])
      s.e
      (by simp [Move41Site.sourceTet₀,Tet.verts])
      hae hAnchor

  have h1 : ¬ FullResidual D s.sourceTet₁ := by
    intro hh
    exact hh s.a
      (by simp [Move41Site.sourceTet₁,Tet.verts])
      s.e
      (by simp [Move41Site.sourceTet₁,Tet.verts])
      hae hAnchor

  have h2 : ¬ FullResidual D s.sourceTet₂ := by
    intro hh
    exact hh s.a
      (by simp [Move41Site.sourceTet₂,Tet.verts])
      s.e
      (by simp [Move41Site.sourceTet₂,Tet.verts])
      hae hAnchor

  have hb := hSpoke s.b (Or.inl rfl)
  have hc := hSpoke s.c (Or.inr (Or.inl rfl))
  have he := hSpoke s.d (Or.inr (Or.inr rfl))

  change D (edge s.e s.b) ↔ C (edge s.a s.b) at hb
  change D (edge s.e s.c) ↔ C (edge s.a s.c) at hc
  change D (edge s.e s.d) ↔ C (edge s.a s.d) at he

  rw [edge_comm s.e s.b] at hb
  rw [edge_comm s.e s.c] at hc
  rw [edge_comm s.e s.d] at he

  have hbc' :
      D (edge s.b s.c) ↔ C (edge s.b s.c) :=
    hOld s.b s.c hbe hce hbc

  have hbd' :
      D (edge s.b s.d) ↔ C (edge s.b s.d) :=
    hOld s.b s.d hbe hde hbd

  have hcd' :
      D (edge s.c s.d) ↔ C (edge s.c s.d) :=
    hOld s.c s.d hce hde hcd

  have h3 :
      FullResidual D s.sourceTet₃ ↔
        FullResidual C s.targetTet := by

    change FullResidual D
        (⟨s.b,s.c,s.d,s.e⟩ : Tet) ↔
      FullResidual C
        (⟨s.a,s.b,s.c,s.d⟩ : Tet)

    rw [full_six D _ _ _ _ hbc hbd hbe hcd hce hde,
        full_six C _ _ _ _ hab hac had hbc hbd hcd]

    rw [hbc',hbd',hcd',hb,hc,he]
    tauto

  rw [junctionCount_move41_split hl D,hExterior]

  by_cases ht : FullResidual C s.targetTet
  · have h3t := h3.mpr ht
    simp [junctionCount,Move41Site.sourceTets,
      Move41Site.replace,h0,h1,h2,h3t,ht]
  · have h3f : ¬ FullResidual D s.sourceTet₃ :=
      fun hh => ht (h3.mp hh)
    simp [junctionCount,Move41Site.sourceTets,
      Move41Site.replace,h0,h1,h2,h3f,ht]

end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.fullResidual_sameTet
#print axioms Poincare.NativeResidual.junctionCount_move41_split
#print axioms Poincare.NativeResidual.native_anchored_junctionCount_eq
