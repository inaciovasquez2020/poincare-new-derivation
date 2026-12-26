import Poincare.U16ExactBarrier.U16FacetReplacement

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 4000000

theorem move41_cone_exact (s : Move41Site) (f : U16.VS) :
    U16.cone (facetOf s.targetTet) s.e f ↔
      ∃ t ∈ s.sourceTets, f = facetOf t := by
  have hd := s.distinct
  simp at hd
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp [facetOf, Move41Site.targetTet, Tet.verts] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨s.sourceTet₃, by simp [Move41Site.sourceTets], ?_⟩
      funext w
      apply propext
      simp [U16.swap, facetOf, Move41Site.targetTet,
        Move41Site.sourceTet₃, Tet.verts]
      aesop
    · refine ⟨s.sourceTet₂, by simp [Move41Site.sourceTets], ?_⟩
      funext w
      apply propext
      simp [U16.swap, facetOf, Move41Site.targetTet,
        Move41Site.sourceTet₂, Tet.verts]
      aesop
    · refine ⟨s.sourceTet₁, by simp [Move41Site.sourceTets], ?_⟩
      funext w
      apply propext
      simp [U16.swap, facetOf, Move41Site.targetTet,
        Move41Site.sourceTet₁, Tet.verts]
      aesop
    · refine ⟨s.sourceTet₀, by simp [Move41Site.sourceTets], ?_⟩
      funext w
      apply propext
      simp [U16.swap, facetOf, Move41Site.targetTet,
        Move41Site.sourceTet₀, Tet.verts]
      aesop
  · rintro ⟨t, ht, rfl⟩
    simp [Move41Site.sourceTets] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨s.d, by simp [facetOf, Move41Site.targetTet,
          Tet.verts], ?_⟩
      funext w
      apply propext
      simp [U16.swap, facetOf, Move41Site.targetTet,
        Move41Site.sourceTet₀, Tet.verts]
      aesop
    · refine ⟨s.c, by simp [facetOf, Move41Site.targetTet,
          Tet.verts], ?_⟩
      funext w
      apply propext
      simp [U16.swap, facetOf, Move41Site.targetTet,
        Move41Site.sourceTet₁, Tet.verts]
      aesop
    · refine ⟨s.b, by simp [facetOf, Move41Site.targetTet,
          Tet.verts], ?_⟩
      funext w
      apply propext
      simp [U16.swap, facetOf, Move41Site.targetTet,
        Move41Site.sourceTet₂, Tet.verts]
      aesop
    · refine ⟨s.a, by simp [facetOf, Move41Site.targetTet,
          Tet.verts], ?_⟩
      funext w
      apply propext
      simp [U16.swap, facetOf, Move41Site.targetTet,
        Move41Site.sourceTet₃, Tet.verts]
      aesop

theorem move41_cone_mem_iff
    {K : Triangulation} {s : Move41Site}
    (hs : s.LegalIn K) (f : U16.VS) :
    U16.cone (facetOf s.targetTet) s.e f ↔
      facets K f ∧ f s.e := by
  constructor
  · intro hc
    obtain ⟨t, ht, hf⟩ := (move41_cone_exact s f).1 hc
    have hlen := hs.sourceOccursExactlyOnce t ht
    have hne :
        K.tets.filter (fun u => sameTetVerticesBool u t) ≠ [] := by
      intro h
      simp [h] at hlen
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
    have hu' : u ∈ K.tets ∧ SameTetVertices u t := by
      simpa [sameTetVerticesBool_eq_true_iff] using hu
    have he : f s.e := by
      obtain ⟨z, hz, hswap⟩ := hc
      rw [hswap]
      exact Or.inr rfl
    exact ⟨⟨u, hu'.1,
      hf.trans ((facetOf_eq_iff u t).2 hu'.2).symm⟩, he⟩
  · rintro ⟨⟨t, ht, rfl⟩, he⟩
    obtain ⟨u, hu, hsame⟩ := hs.centerSaturated t ht he
    exact (move41_cone_exact s (facetOf t)).2
      ⟨u, hu, (facetOf_eq_iff t u).2 hsame⟩

theorem move41_facet_sound
    {K : Triangulation} {s : Move41Site}
    (hs : s.LegalIn K) :
    U16.M41 (facets K) (facets (s.replace K)) := by
  have hd := s.distinct
  simp at hd
  refine ⟨facetOf s.targetTet, s.e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨s.a, s.b, s.c, s.d, ?_, ?_⟩
    · unfold U16.D4
      aesop
    · funext w
      apply propext
      simp [facetOf, Move41Site.targetTet, Tet.verts, U16.q4]
  · simp [facetOf, Move41Site.targetTet, Tet.verts]
    aesop
  · intro f hf
    exact ((move41_cone_mem_iff hs f).1 hf).1
  · intro f hf he
    exact (move41_cone_mem_iff hs f).2 ⟨hf, he⟩
  · rintro ⟨t, ht, h⟩
    exact hs.targetAbsent t ht
      ((facetOf_eq_iff t s.targetTet).1 h.symm)
  · rw [move41_facets_exact hs]
    funext f
    apply propext
    simp only [U16.repl, U16.one, move41_cone_mem_iff hs f]
    constructor
    · rintro (⟨hf, he⟩ | h)
      · exact Or.inl ⟨hf, fun hc => he hc.2⟩
      · exact Or.inr h
    · rintro (⟨hf, hc⟩ | h)
      · exact Or.inl ⟨hf, fun he => hc ⟨hf, he⟩⟩
      · exact Or.inr h

theorem move14_facet_sound
    {K : Triangulation} {s : Move41Site}
    (hs : s.LegalIn K) :
    U16.Move U16.Kind.m14
      (facets (s.replace K)) (facets K) := by
  exact move41_facet_sound hs

#print axioms move41_cone_exact
#print axioms move41_cone_mem_iff
#print axioms move41_facet_sound
#print axioms move14_facet_sound

end Poincare.U16ExactBarrier
