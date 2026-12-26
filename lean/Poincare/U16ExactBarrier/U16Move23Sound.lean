import Poincare.U16ExactBarrier.U16FacetErase

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 4000000

theorem facetOf_q4 (a b c d : Nat) :
    facetOf (⟨a,b,c,d⟩ : Tet) = U16.q4 a b c d := by
  funext v
  apply propext
  simp [facetOf, Tet.verts, U16.q4]

theorem realized_facet
    {K : Triangulation} {t : Tet}
    (h : ∃ u ∈ K.tets, SameTetVertices u t) :
    facets K (facetOf t) := by
  obtain ⟨u, hu, hs⟩ := h
  exact ⟨u, hu, ((facetOf_eq_iff u t).2 hs).symm⟩

theorem move23_facet_sound
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move23Site)
    (hs : s.LegalIn K) :
    U16.M23 (facets K) (facets (s.replace K)) := by
  have hd := s.distinct
  simp at hd
  have hl := realized_facet hs.1.1
  have hr := realized_facet hs.1.2

  have hlq : facetOf s.leftTet =
      U16.q4 s.a s.b s.c s.d :=
    facetOf_q4 _ _ _ _

  have hrq : facetOf s.rightTet =
      U16.q4 s.a s.b s.c s.e :=
    facetOf_q4 _ _ _ _

  have h0q : facetOf s.newTet₀ =
      U16.q4 s.d s.e s.a s.b := by
    funext v
    apply propext
    simp [facetOf, Move23Site.newTet₀, Tet.verts, U16.q4]
    aesop

  have h1q : facetOf s.newTet₁ =
      U16.q4 s.d s.e s.a s.c := by
    funext v
    apply propext
    simp [facetOf, Move23Site.newTet₁, Tet.verts, U16.q4]
    aesop

  have h2q : facetOf s.newTet₂ =
      U16.q4 s.d s.e s.b s.c := by
    funext v
    apply propext
    simp [facetOf, Move23Site.newTet₂, Tet.verts, U16.q4]
    aesop

  have hp := hcore.2.1
  have hp' :
      (eraseFirstSameTet s.leftTet K.tets).Pairwise
        (fun t u => ¬ SameTetVertices t u) :=
    hp.sublist (eraseFirstSameTet_sublist _ _)

  refine ⟨s.a, s.b, s.c, s.d, s.e,
    ?_, ?_, ?_, ?_, ?_⟩

  · unfold U16.D5 U16.D4
    aesop

  · exact hlq ▸ hl

  · exact hrq ▸ hr

  · rintro f ⟨t, ht, rfl⟩ hfd hfe
    exact hs.2.2 t ht ⟨hfd, hfe⟩

  · funext f
    apply propext

    have hleft := eraseFirstSameTet_mem_exact
      s.leftTet K.tets hp

    have hright := eraseFirstSameTet_mem_exact
      s.rightTet (eraseFirstSameTet s.leftTet K.tets) hp'

    have hsurvive (t : Tet) :
        t ∈ eraseFirstSameTet s.rightTet
          (eraseFirstSameTet s.leftTet K.tets) ↔
        t ∈ K.tets ∧
          facetOf t ≠ facetOf s.leftTet ∧
          facetOf t ≠ facetOf s.rightTet := by
      rw [hright t, hleft t]
      rw [← facetOf_eq_iff t s.leftTet,
        ← facetOf_eq_iff t s.rightTet]
      tauto

    simp only [facets, Move23Site.replace,
      List.mem_cons, U16.repl, U16.two, U16.three]

    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht with rfl | rfl | rfl | ht
      · exact Or.inr (Or.inl h0q)
      · exact Or.inr (Or.inr (Or.inr h1q))
      · exact Or.inr (Or.inr (Or.inl h2q))
      · have hh := (hsurvive t).1 ht
        apply Or.inl
        refine ⟨⟨t, hh.1, rfl⟩, ?_⟩
        rintro (h | h)
        · exact hh.2.1 (h.trans hlq.symm)
        · exact hh.2.2 (h.trans hrq.symm)

    · rintro (⟨⟨t, ht, rfl⟩, hn⟩ | ha)
      · have hh :
            t ∈ eraseFirstSameTet s.rightTet
              (eraseFirstSameTet s.leftTet K.tets) := by
          apply (hsurvive t).2
          refine ⟨ht, ?_, ?_⟩
          · intro h
            exact hn (Or.inl (h.trans hlq))
          · intro h
            exact hn (Or.inr (h.trans hrq))
        exact ⟨t, Or.inr (Or.inr (Or.inr hh)), rfl⟩
      · rcases ha with h | h | h
        · exact ⟨s.newTet₀, Or.inl rfl,
            h.trans h0q.symm⟩
        · exact ⟨s.newTet₂, Or.inr (Or.inr (Or.inl rfl)),
            h.trans h2q.symm⟩
        · exact ⟨s.newTet₁, Or.inr (Or.inl rfl),
            h.trans h1q.symm⟩

#print axioms facetOf_q4
#print axioms realized_facet
#print axioms move23_facet_sound

end Poincare.U16ExactBarrier
