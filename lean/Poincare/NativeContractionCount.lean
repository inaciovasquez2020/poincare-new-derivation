import Poincare.NativeResidualContraction
import Mathlib.Tactic

namespace Poincare.NativeResidual

open ResidualClosureBridge

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

private theorem closed_resolved
    (K : Triangulation)
    (S : Finset Nat → Prop) :
    Closed (nativeRules K) (Resolved K S) := by
  intro p q r ht
  refine ⟨?_,?_,?_⟩
  · intro hp hq P hs hc
    exact (hc p q r ht).1
      (hp P hs hc) (hq P hs hc)
  · intro hp hr P hs hc
    exact (hc p q r ht).2.1
      (hp P hs hc) (hr P hs hc)
  · intro hq hr P hs hc
    exact (hc p q r ht).2.2
      (hq P hs hc) (hr P hs hc)

private def full6
    (C : Finset Nat → Prop)
    (a b c d : Nat) : Prop :=
  ¬ C (edge a b) ∧
  ¬ C (edge a c) ∧
  ¬ C (edge a d) ∧
  ¬ C (edge b c) ∧
  ¬ C (edge b d) ∧
  ¬ C (edge c d)

private theorem full_six
    (C : Finset Nat → Prop)
    (a b c d : Nat)
    (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    FullResidual C (⟨a,b,c,d⟩ : Tet) ↔
      full6 C a b c d := by

  unfold full6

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


/-- Isolate the five Boolean counting decisions
    from the native geometric context. -/
private theorem patch_count_from_implications
    (D : Finset Nat → Prop)
    (p q r u v : Tet)
    (hp :
      FullResidual D p →
        FullResidual D r ∨
        FullResidual D u ∨
        FullResidual D v)
    (hq :
      FullResidual D q →
        FullResidual D r ∨
        FullResidual D u ∨
        FullResidual D v)
    (hpq :
      FullResidual D p →
      FullResidual D q →
        FullResidual D r ∧
        FullResidual D u ∧
        FullResidual D v) :
    junctionCount D [p,q] ≤
      junctionCount D [r,u,v] := by
  classical
  by_cases h0 : FullResidual D p <;>
    by_cases h1 : FullResidual D q <;>
    by_cases h2 : FullResidual D r <;>
    by_cases h3 : FullResidual D u <;>
    by_cases h4 : FullResidual D v <;>
    simp_all [junctionCount]

/-- Local counting bound for a residual diagonal.
    Both patches are evaluated using the same
    fine least-resolution closure. -/
theorem residual_contraction_local_count
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hde : ¬ Resolved (s.replace K) S
      (edge s.d s.e)) :
    let D := Resolved (s.replace K) S
    junctionCount D [s.leftTet,s.rightTet] ≤
      junctionCount D [s.newTet₀,s.newTet₁,s.newTet₂] := by

  classical

  let D := Resolved (s.replace K) S

  change ¬ D (edge s.d s.e) at hde

  change junctionCount D [s.leftTet,s.rightTet] ≤
    junctionCount D [s.newTet₀,s.newTet₁,s.newTet₂]

  have hd := s.distinct
  simp at hd

  rcases hd with
    ⟨⟨hab,hac,had,hae⟩,
     ⟨hbc,hbd,hbe⟩,
     ⟨hcd,hce⟩,hde'⟩

  have hDc : Closed
      (nativeRules (s.replace K)) D :=
    closed_resolved _ _

  have face (x y z : Nat)
      (hn : [x,y,z].Nodup)
      (hf : CommonFace K s x y z) :
      FaceClosed D x y z :=
    hDc _ _ _
      ⟨x,y,z,hn,
        (exact_native_move23_face_decomposition
          hc s hl x y z hn).2.mpr
            (Or.inl hf),
        rfl,rfl,rfl⟩

  have fd₀ : FaceClosed D s.a s.b s.d :=
    face _ _ _
      (by simp [hab,had,hbd])
      (by simp [CommonFace,BoundaryFace,
        SameTripleVertices])

  have fd₁ : FaceClosed D s.a s.c s.d :=
    face _ _ _
      (by simp [hac,had,hcd])
      (by simp [CommonFace,BoundaryFace,
        SameTripleVertices])

  have fd₂ : FaceClosed D s.b s.c s.d :=
    face _ _ _
      (by simp [hbc,hbd,hcd])
      (by simp [CommonFace,BoundaryFace,
        SameTripleVertices])

  have fe₀ : FaceClosed D s.a s.b s.e :=
    face _ _ _
      (by simp [hab,hae,hbe])
      (by simp [CommonFace,BoundaryFace,
        SameTripleVertices])

  have fe₁ : FaceClosed D s.a s.c s.e :=
    face _ _ _
      (by simp [hac,hae,hce])
      (by simp [CommonFace,BoundaryFace,
        SameTripleVertices])

  have fe₂ : FaceClosed D s.b s.c s.e :=
    face _ _ _
      (by simp [hbc,hbe,hce])
      (by simp [CommonFace,BoundaryFace,
        SameTripleVertices])

  unfold FaceClosed at fd₀ fd₁ fd₂ fe₀ fe₁ fe₂

  have hleft :
      FullResidual D s.leftTet ↔
      full6 D s.a s.b s.c s.d :=
    full_six D _ _ _ _
      hab hac had hbc hbd hcd

  have hright :
      FullResidual D s.rightTet ↔
      full6 D s.a s.b s.c s.e :=
    full_six D _ _ _ _
      hab hac hae hbc hbe hce

  have hn₀ :
      FullResidual D s.newTet₀ ↔
      full6 D s.a s.b s.d s.e :=
    full_six D _ _ _ _
      hab had hae hbd hbe hde'

  have hn₁ :
      FullResidual D s.newTet₁ ↔
      full6 D s.a s.c s.d s.e :=
    full_six D _ _ _ _
      hac had hae hcd hce hde'

  have hn₂ :
      FullResidual D s.newTet₂ ↔
      full6 D s.b s.c s.d s.e :=
    full_six D _ _ _ _
      hbc hbd hbe hcd hce hde'

  have hL :
      FullResidual D s.leftTet →
      FullResidual D s.newTet₀ ∨
      FullResidual D s.newTet₁ ∨
      FullResidual D s.newTet₂ := by

    intro hh
    have h := hleft.mp hh
    unfold full6 at h

    obtain ⟨hab0,hac0,had0,hbc0,hbd0,hcd0⟩ := h

    by_cases hae0 : D (edge s.a s.e)

    · have hbe0 : ¬ D (edge s.b s.e) :=
        fun hbe => hab0 (fe₀.2.2 hae0 hbe)

      have hce0 : ¬ D (edge s.c s.e) :=
        fun hce => hac0 (fe₁.2.2 hae0 hce)

      exact Or.inr (Or.inr
        (hn₂.mpr
          ⟨hbc0,hbd0,hbe0,hcd0,hce0,hde⟩))

    · by_cases hbe0 : D (edge s.b s.e)

      · have hce0 : ¬ D (edge s.c s.e) :=
          fun hce => hbc0 (fe₂.2.2 hbe0 hce)

        exact Or.inr (Or.inl
          (hn₁.mpr
            ⟨hac0,had0,hae0,hcd0,hce0,hde⟩))

      · exact Or.inl
          (hn₀.mpr
            ⟨hab0,had0,hae0,hbd0,hbe0,hde⟩)

  have hR :
      FullResidual D s.rightTet →
      FullResidual D s.newTet₀ ∨
      FullResidual D s.newTet₁ ∨
      FullResidual D s.newTet₂ := by

    intro hh
    have h := hright.mp hh
    unfold full6 at h

    obtain ⟨hab0,hac0,hae0,hbc0,hbe0,hce0⟩ := h

    by_cases had0 : D (edge s.a s.d)

    · have hbd0 : ¬ D (edge s.b s.d) :=
        fun hbd => hab0 (fd₀.2.2 had0 hbd)

      have hcd0 : ¬ D (edge s.c s.d) :=
        fun hcd => hac0 (fd₁.2.2 had0 hcd)

      exact Or.inr (Or.inr
        (hn₂.mpr
          ⟨hbc0,hbd0,hbe0,hcd0,hce0,hde⟩))

    · by_cases hbd0 : D (edge s.b s.d)

      · have hcd0 : ¬ D (edge s.c s.d) :=
          fun hcd => hbc0 (fd₂.2.2 hbd0 hcd)

        exact Or.inr (Or.inl
          (hn₁.mpr
            ⟨hac0,had0,hae0,hcd0,hce0,hde⟩))

      · exact Or.inl
          (hn₀.mpr
            ⟨hab0,had0,hae0,hbd0,hbe0,hde⟩)

  have hBoth :
      FullResidual D s.leftTet →
      FullResidual D s.rightTet →
      FullResidual D s.newTet₀ ∧
      FullResidual D s.newTet₁ ∧
      FullResidual D s.newTet₂ := by

    intro hh hg

    have h := hleft.mp hh
    have g := hright.mp hg

    unfold full6 at h g

    obtain ⟨hab0,hac0,had0,hbc0,hbd0,hcd0⟩ := h
    obtain ⟨_,_,hae0,_,hbe0,hce0⟩ := g

    exact ⟨
      hn₀.mpr
        ⟨hab0,had0,hae0,hbd0,hbe0,hde⟩,
      hn₁.mpr
        ⟨hac0,had0,hae0,hcd0,hce0,hde⟩,
      hn₂.mpr
        ⟨hbc0,hbd0,hbe0,hcd0,hce0,hde⟩⟩

  exact patch_count_from_implications
    D s.leftTet s.rightTet
    s.newTet₀ s.newTet₁ s.newTet₂
    hL hR hBoth

/-- Contraction of a residual diagonal cannot
    increase the global native junction count. -/
theorem native_residual_contraction_junctionCount_le
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hde : ¬ Resolved (s.replace K) S
      (edge s.d s.e)) :
    junctionCount (Resolved K S) K.tets ≤
      junctionCount (Resolved (s.replace K) S)
        (s.replace K).tets := by

  classical

  let C := Resolved K S
  let D := Resolved (s.replace K) S

  change junctionCount C K.tets ≤
    junctionCount D (s.replace K).tets

  have hclosure :
      ∀ f, D f → C f :=
    (native_residual_diagonal_contraction
      hc s hl S hde).1

  have hanti :=
    junctionCount_antitone C D K.tets hclosure

  have hlocal :=
    residual_contraction_local_count
      hc s hl S hde

  have hsplit :
      junctionCount D K.tets =
      junctionCount D (s.unchangedTets K) +
      junctionCount D [s.leftTet,s.rightTet] := by

    exact
      (hc.move23Site_unchanged_filter_length_add_local_eq
        s hl (FullResidual D)
        (fun _ _ hh => fullResidual_sameTet D hh)).symm

  have hnew :
      junctionCount D (s.replace K).tets =
      junctionCount D
        [s.newTet₀,s.newTet₁,s.newTet₂] +
      junctionCount D (s.unchangedTets K) := by

    have happ (L M : List Tet) :
        junctionCount D (L ++ M) =
          junctionCount D L + junctionCount D M := by
      simp only [junctionCount, List.filter_append,
        List.length_append]

    rw [s.replace_tets_eq K]

    exact happ
      [s.newTet₀,s.newTet₁,s.newTet₂]
      (s.unchangedTets K)

  change
    junctionCount D [s.leftTet,s.rightTet] ≤
      junctionCount D
        [s.newTet₀,s.newTet₁,s.newTet₂]
    at hlocal

  omega

end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.residual_contraction_local_count
#print axioms Poincare.NativeResidual.native_residual_contraction_junctionCount_le
