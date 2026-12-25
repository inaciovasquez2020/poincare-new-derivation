import Poincare.U16ExactBarrier.U16Move32Saturation

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 4000000

theorem move32_facet_sound
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move32Site)
    (hs : s.LegalIn K) :
    U16.M32 (facets K) (facets (s.replace K)) := by
  have hfive := hcore.move32Site_distinct s hs.1
  have hd := hfive
  simp at hd

  have h0 := realized_facet hs.1.1
  have h1 := realized_facet hs.1.2.1
  have h2 := realized_facet hs.1.2.2

  have h0q : facetOf s.targetTet₀ =
      U16.q4 s.d s.e s.a s.b := by
    funext v
    apply propext
    simp [facetOf, Move32Site.targetTet₀, Tet.verts, U16.q4]
    aesop

  have h1q : facetOf s.targetTet₁ =
      U16.q4 s.d s.e s.a s.c := by
    funext v
    apply propext
    simp [facetOf, Move32Site.targetTet₁, Tet.verts, U16.q4]
    aesop

  have h2q : facetOf s.targetTet₂ =
      U16.q4 s.d s.e s.b s.c := by
    funext v
    apply propext
    simp [facetOf, Move32Site.targetTet₂, Tet.verts, U16.q4]
    aesop

  have hlq : facetOf s.sourceTet₀ =
      U16.q4 s.a s.b s.c s.d :=
    facetOf_q4 _ _ _ _

  have hrq : facetOf s.sourceTet₁ =
      U16.q4 s.a s.b s.c s.e :=
    facetOf_q4 _ _ _ _

  have hp := hcore.2.1

  have hp1 :
      (eraseFirstSameTet s.targetTet₀ K.tets).Pairwise
        (fun t u => ¬ SameTetVertices t u) :=
    hp.sublist (eraseFirstSameTet_sublist _ _)

  have hp2 :
      (eraseFirstSameTet s.targetTet₁
        (eraseFirstSameTet s.targetTet₀ K.tets)).Pairwise
        (fun t u => ¬ SameTetVertices t u) :=
    hp1.sublist (eraseFirstSameTet_sublist _ _)

  refine ⟨s.a, s.b, s.c, s.d, s.e,
    ?_, ?_, ?_, ?_, ?_⟩

  · unfold U16.D5 U16.D4
    aesop

  · intro f hf
    rcases hf with h | h | h
    · rw [h, ← h0q]
      exact h0
    · rw [h, ← h2q]
      exact h2
    · rw [h, ← h1q]
      exact h1

  · rintro f ⟨t, ht, rfl⟩ hfd hfe
    rcases move32_edge_saturated hcore s hs t ht hfd hfe
      with h | h | h
    · exact Or.inl
        (((facetOf_eq_iff t s.targetTet₀).2 h).trans h0q)
    · exact Or.inr (Or.inr
        (((facetOf_eq_iff t s.targetTet₁).2 h).trans h1q))
    · exact Or.inr (Or.inl
        (((facetOf_eq_iff t s.targetTet₂).2 h).trans h2q))

  · rintro f ⟨t, ht, rfl⟩ ha hb hc
    exact hs.2.2 t ht ⟨ha, hb, hc⟩

  · funext f
    apply propext

    have he0 := eraseFirstSameTet_mem_exact
      s.targetTet₀ K.tets hp

    have he1 := eraseFirstSameTet_mem_exact
      s.targetTet₁
      (eraseFirstSameTet s.targetTet₀ K.tets) hp1

    have he2 := eraseFirstSameTet_mem_exact
      s.targetTet₂
      (eraseFirstSameTet s.targetTet₁
        (eraseFirstSameTet s.targetTet₀ K.tets)) hp2

    have hsurvive (t : Tet) :
        t ∈ s.unchangedTets K ↔
        t ∈ K.tets ∧
          facetOf t ≠ facetOf s.targetTet₀ ∧
          facetOf t ≠ facetOf s.targetTet₁ ∧
          facetOf t ≠ facetOf s.targetTet₂ := by
      unfold Move32Site.unchangedTets
      rw [he2 t, he1 t, he0 t]
      rw [← facetOf_eq_iff t s.targetTet₀,
        ← facetOf_eq_iff t s.targetTet₁,
        ← facetOf_eq_iff t s.targetTet₂]
      tauto

    simp only [facets, Move32Site.replace,
      List.mem_cons, U16.repl, U16.two, U16.three]

    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht with rfl | rfl | ht
      · exact Or.inr (Or.inl hlq)
      · exact Or.inr (Or.inr hrq)
      · have hh := (hsurvive t).1 ht
        apply Or.inl
        refine ⟨⟨t, hh.1, rfl⟩, ?_⟩
        rintro (h | h | h)
        · exact hh.2.1 (h.trans h0q.symm)
        · exact hh.2.2.2 (h.trans h2q.symm)
        · exact hh.2.2.1 (h.trans h1q.symm)

    · rintro (⟨⟨t, ht, rfl⟩, hn⟩ | ha)
      · have hh : t ∈ s.unchangedTets K := by
          apply (hsurvive t).2
          refine ⟨ht, ?_, ?_, ?_⟩
          · intro h
            exact hn (Or.inl (h.trans h0q))
          · intro h
            exact hn (Or.inr (Or.inr (h.trans h1q)))
          · intro h
            exact hn (Or.inr (Or.inl (h.trans h2q)))
        exact ⟨t, Or.inr (Or.inr hh), rfl⟩
      · rcases ha with h | h
        · exact ⟨s.sourceTet₀, Or.inl rfl,
            h.trans hlq.symm⟩
        · exact ⟨s.sourceTet₁, Or.inr (Or.inl rfl),
            h.trans hrq.symm⟩

#print axioms move32_facet_sound

end Poincare.U16ExactBarrier
