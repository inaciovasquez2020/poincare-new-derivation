import Poincare.TriangulationTopologicalGeometricCompactness
import Mathlib.Topology.Separation.Hausdorff

open Set

namespace Poincare

/-- A compact region replacement with a relative local homeomorphism
extends across the common exterior. The equality of overlaps and
pointwise fixation are genuine hypotheses, not inferred from vertex sets. -/
theorem g3_compact_region_gluing
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (A B E : Set X)
    (hA : IsCompact A) (hB : IsCompact B) (hE : IsCompact E)
    (e : A ≃ₜ B)
    (hOverlap : A ∩ E = B ∩ E)
    (hFix : ∀ p : A, p.1 ∈ E → (e p).1 = p.1) :
    Nonempty (↥(A ∪ E) ≃ₜ ↥(B ∪ E)) := by
  classical
  let F : ↥(A ∪ E) → ↥(B ∪ E) := fun p =>
    if hp : p.1 ∈ A then
      ⟨(e ⟨p.1, hp⟩).1, Or.inl (e ⟨p.1, hp⟩).2⟩
    else
      ⟨p.1, Or.inr (p.2.resolve_left hp)⟩
  have hLocal (p : ↥(A ∪ E)) (hp : p.1 ∈ A) :
      (F p).1 = (e ⟨p.1, hp⟩).1 := by
    simp [F, hp]
  have hExterior (p : ↥(A ∪ E)) (hp : p.1 ∈ E) :
      (F p).1 = p.1 := by
    by_cases ha : p.1 ∈ A
    · rw [hLocal p ha]
      exact hFix ⟨p.1, ha⟩ hp
    · simp [F, ha]
  let A' : Set ↥(A ∪ E) := {p | p.1 ∈ A}
  let E' : Set ↥(A ∪ E) := {p | p.1 ∈ E}
  have hAc : IsClosed A' := hA.isClosed.preimage continuous_subtype_val
  have hEc : IsClosed E' := hE.isClosed.preimage continuous_subtype_val
  have hCA : ContinuousOn F A' := by
    rw [continuousOn_iff_continuous_restrict]
    let inA : A' → A := fun p => ⟨p.1.1, p.2⟩
    let outB : B → ↥(B ∪ E) := fun p => ⟨p.1, Or.inl p.2⟩
    have hin : Continuous inA :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have hout : Continuous outB :=
      Continuous.subtype_mk continuous_subtype_val _
    have hc : Continuous (outB ∘ e ∘ inA) :=
      hout.comp (e.continuous.comp hin)
    convert hc using 1
    funext p
    apply Subtype.ext
    exact hLocal p.1 p.2
  have hCE : ContinuousOn F E' := by
    rw [continuousOn_iff_continuous_restrict]
    let outE : E' → ↥(B ∪ E) := fun p => ⟨p.1.1, Or.inr p.2⟩
    have hc : Continuous outE :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    convert hc using 1
    funext p
    apply Subtype.ext
    exact hExterior p.1 p.2
  have hcover : A' ∪ E' = Set.univ := by
    ext p
    simp only [A', E', mem_union, mem_setOf_eq, mem_univ, iff_true]
    exact p.2
  have hc := hCA.union_of_isClosed hCE hAc hEc
  rw [hcover] at hc
  have hCont : Continuous F := continuousOn_univ.mp hc
  have hInj : Function.Injective F := by
    intro p q hpq
    have hv : (F p).1 = (F q).1 := congrArg Subtype.val hpq
    by_cases hp : p.1 ∈ A
    · by_cases hq : q.1 ∈ A
      · rw [hLocal p hp, hLocal q hq] at hv
        have he : e ⟨p.1, hp⟩ = e ⟨q.1, hq⟩ := Subtype.ext hv
        exact Subtype.ext (congrArg (fun a : A => a.1) (e.injective he))
      · have hqE := q.2.resolve_left hq
        rw [hLocal p hp, hExterior q hqE] at hv
        have hqB : q.1 ∈ B := hv ▸ (e ⟨p.1, hp⟩).2
        have hqAE : q.1 ∈ A ∩ E := by
          rw [hOverlap]
          exact ⟨hqB, hqE⟩
        exact (hq hqAE.1).elim
    · have hpE := p.2.resolve_left hp
      by_cases hq : q.1 ∈ A
      · rw [hExterior p hpE, hLocal q hq] at hv
        have hpB : p.1 ∈ B := hv.symm ▸ (e ⟨q.1, hq⟩).2
        have hpAE : p.1 ∈ A ∩ E := by
          rw [hOverlap]
          exact ⟨hpB, hpE⟩
        exact (hp hpAE.1).elim
      · have hqE := q.2.resolve_left hq
        rw [hExterior p hpE, hExterior q hqE] at hv
        exact Subtype.ext hv
  have hSurj : Function.Surjective F := by
    intro q
    by_cases hq : q.1 ∈ B
    · let b : B := ⟨q.1, hq⟩
      let a : A := e.symm b
      let p : ↥(A ∪ E) := ⟨a.1, Or.inl a.2⟩
      refine ⟨p, Subtype.ext ?_⟩
      rw [hLocal p a.2]
      change (e (e.symm b)).1 = b.1
      rw [e.apply_symm_apply]
    · have hqE := q.2.resolve_left hq
      let p : ↥(A ∪ E) := ⟨q.1, Or.inr hqE⟩
      exact ⟨p, Subtype.ext (hExterior p hqE)⟩
  letI : CompactSpace ↥(A ∪ E) :=
    isCompact_iff_compactSpace.mp (hA.union hE)
  exact ⟨IsHomeomorph.homeomorph F
    ((isHomeomorph_iff_continuous_bijective).2 ⟨hCont, hInj, hSurj⟩)⟩

/-- Use the repository's actual geometric realization of a list of tets. -/
noncomputable def g3RegionSpace (ts : List Tet) : Set (Nat → ℝ) :=
  (triangulationTopologicalGeometricComplex ⟨ts⟩).space

theorem g3_regionSpace_compact (ts : List Tet) :
    IsCompact (g3RegionSpace ts) :=
  triangulationTopologicalGeometricComplex_space_isCompact ⟨ts⟩

theorem g3_regionSpace_perm_append
    {K : Triangulation} (region exterior : List Tet)
    (h : K.tets.Perm (region ++ exterior)) :
    (triangulationTopologicalGeometricComplex K).space =
      g3RegionSpace region ∪ g3RegionSpace exterior := by
  unfold g3RegionSpace
  ext x
  simp only [triangulationTopologicalGeometricComplex_space_eq_tetrahedronUnion,
    Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨t, ht, hx⟩
    rcases List.mem_append.mp (h.mem_iff.mp ht) with hr | he
    · exact Or.inl ⟨t, hr, hx⟩
    · exact Or.inr ⟨t, he, hx⟩
  · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
    · exact ⟨t, h.mem_iff.mpr (List.mem_append.mpr (Or.inl ht)), hx⟩
    · exact ⟨t, h.mem_iff.mpr (List.mem_append.mpr (Or.inr ht)), hx⟩

/-- Actual carrier homeomorphism for an arbitrary represented region
replacement, conditional on its relative local homeomorphism and exact
geometric overlap. No ball classification or Poincare premise is used. -/
theorem g3_represented_region_homeomorphic
    {K L : Triangulation} (old new exterior : List Tet)
    (hK : K.tets.Perm (old ++ exterior))
    (hL : L.tets.Perm (new ++ exterior))
    (e : g3RegionSpace old ≃ₜ g3RegionSpace new)
    (hOverlap : g3RegionSpace old ∩ g3RegionSpace exterior =
      g3RegionSpace new ∩ g3RegionSpace exterior)
    (hFix : ∀ p : g3RegionSpace old, p.1 ∈ g3RegionSpace exterior →
      (e p).1 = p.1) :
    Nonempty (triangulationTopologicalGeometricCarrier K ≃ₜ
      triangulationTopologicalGeometricCarrier L) := by
  obtain ⟨f⟩ := g3_compact_region_gluing _ _ _
    (g3_regionSpace_compact old) (g3_regionSpace_compact new)
    (g3_regionSpace_compact exterior) e hOverlap hFix
  let h₁ := g3_regionSpace_perm_append old exterior hK
  let h₂ := g3_regionSpace_perm_append new exterior hL
  exact ⟨(Homeomorph.setCongr h₁).trans
    (f.trans (Homeomorph.setCongr h₂).symm)⟩

end Poincare

#print axioms Poincare.g3_compact_region_gluing
#print axioms Poincare.g3_regionSpace_compact
#print axioms Poincare.g3_regionSpace_perm_append
#print axioms Poincare.g3_represented_region_homeomorphic
