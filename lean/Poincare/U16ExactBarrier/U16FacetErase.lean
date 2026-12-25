import Poincare.U16ExactBarrier.U16Move41Sound

namespace Poincare.U16ExactBarrier

theorem eraseFirstSameTet_mem_exact
    (target : Tet) (L : List Tet)
    (hp : L.Pairwise (fun t u => ¬ SameTetVertices t u))
    (t : Tet) :
    t ∈ eraseFirstSameTet target L ↔
      t ∈ L ∧ ¬ SameTetVertices t target := by
  induction L with
  | nil =>
    simp [eraseFirstSameTet]
  | cons a L ih =>
    have hp' := List.pairwise_cons.mp hp
    by_cases ha : SameTetVertices a target
    · have hb := (sameTetVerticesBool_eq_true_iff a target).2 ha
      simp only [eraseFirstSameTet, hb, if_true]
      constructor
      · intro ht
        refine ⟨List.mem_cons_of_mem a ht, ?_⟩
        intro hs
        apply hp'.1 t ht
        exact fun v => (ha v).trans (hs v).symm
      · rintro ⟨ht, hn⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact (hn ha).elim
        · exact ht
    · have hb : sameTetVerticesBool a target = false := by
        cases h : sameTetVerticesBool a target
        · rfl
        · exact (ha
            ((sameTetVerticesBool_eq_true_iff a target).1 h)).elim
      simp only [eraseFirstSameTet, hb, Bool.false_eq_true,
        if_false, List.mem_cons, ih hp'.2]
      constructor
      · rintro (rfl | ⟨ht, hn⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr ht, hn⟩
      · rintro ⟨(rfl | ht), hn⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, hn⟩

theorem eraseFirstSameTet_facets_exact
    (target : Tet) (L : List Tet)
    (hp : L.Pairwise (fun t u => ¬ SameTetVertices t u)) :
    facets ({ tets := eraseFirstSameTet target L } : Triangulation) =
      fun f => facets ({ tets := L } : Triangulation) f ∧
        f ≠ facetOf target := by
  funext f
  apply propext
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h := (eraseFirstSameTet_mem_exact target L hp t).1 ht
    exact ⟨⟨t, h.1, rfl⟩,
      fun he => h.2 ((facetOf_eq_iff t target).1 he)⟩
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    exact ⟨t,
      (eraseFirstSameTet_mem_exact target L hp t).2
        ⟨ht, fun hs => hn ((facetOf_eq_iff t target).2 hs)⟩,
      rfl⟩

#print axioms eraseFirstSameTet_mem_exact
#print axioms eraseFirstSameTet_facets_exact

end Poincare.U16ExactBarrier
