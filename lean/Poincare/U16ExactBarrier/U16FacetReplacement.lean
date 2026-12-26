import Poincare.U16ExactBarrier.Closure
import Poincare.Move41CombinatorialFoundation

namespace Poincare.U16ExactBarrier

def facetOf (t : Tet) : U16.VS :=
  fun v => v ∈ t.verts

def facets (K : Triangulation) : U16.Cx :=
  fun f => ∃ t ∈ K.tets, f = facetOf t

theorem facetOf_eq_iff (t u : Tet) :
    facetOf t = facetOf u ↔ SameTetVertices t u := by
  constructor
  · intro h v
    change facetOf t v ↔ facetOf u v
    rw [h]
  · intro h
    funext v
    exact propext (h v)

theorem move41_unchanged_exact
    {K : Triangulation}
    {s : Move41Site}
    (hs : s.LegalIn K)
    (t : Tet) :
    t ∈ s.unchangedTets K ↔
      t ∈ K.tets ∧ s.e ∉ t.verts := by
  constructor
  · intro ht
    have hK : t ∈ K.tets :=
      mem_of_mem_eraseFirstSameTet
        (mem_of_mem_eraseFirstSameTet
          (mem_of_mem_eraseFirstSameTet
            (mem_of_mem_eraseFirstSameTet ht)))
    refine ⟨hK, ?_⟩
    intro he
    apply Move41Site.center_not_mem_vertexSupport_replace hs
    rw [mem_vertexSupport_iff]
    simp only [allVerts, List.mem_flatMap]
    exact ⟨t, by simp [Move41Site.replace, ht], he⟩
  · rintro ⟨ht, he⟩
    have hnot (source : Tet)
        (hm : source ∈ s.sourceTets) :
        ¬ SameTetVertices t source := by
      intro hsame
      apply he
      apply (hsame s.e).2
      simp [Move41Site.sourceTets] at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        simp [Move41Site.sourceTet₀,
          Move41Site.sourceTet₁,
          Move41Site.sourceTet₂,
          Move41Site.sourceTet₃, Tet.verts]
    apply mem_eraseFirstSameTet_of_mem_of_not_same
    · apply mem_eraseFirstSameTet_of_mem_of_not_same
      · apply mem_eraseFirstSameTet_of_mem_of_not_same
        · exact mem_eraseFirstSameTet_of_mem_of_not_same ht
            (hnot s.sourceTet₀
              (by simp [Move41Site.sourceTets]))
        · exact hnot s.sourceTet₁
            (by simp [Move41Site.sourceTets])
      · exact hnot s.sourceTet₂
          (by simp [Move41Site.sourceTets])
    · exact hnot s.sourceTet₃
        (by simp [Move41Site.sourceTets])

theorem move41_facets_exact
    {K : Triangulation}
    {s : Move41Site}
    (hs : s.LegalIn K) :
    facets (s.replace K) =
      fun f => (facets K f ∧ ¬ f s.e) ∨
        f = facetOf s.targetTet := by
  funext f
  apply propext
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [Move41Site.replace, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Or.inr rfl
    · have h := (move41_unchanged_exact hs t).1 ht
      exact Or.inl ⟨⟨t, h.1, rfl⟩, h.2⟩
  · rintro (⟨⟨t, ht, rfl⟩, he⟩ | rfl)
    · have hu := (move41_unchanged_exact hs t).2
          ⟨ht, he⟩
      exact ⟨t, by simp [Move41Site.replace, hu], rfl⟩
    · exact ⟨s.targetTet,
        by simp [Move41Site.replace], rfl⟩

#print axioms facetOf_eq_iff
#print axioms move41_unchanged_exact
#print axioms move41_facets_exact

end Poincare.U16ExactBarrier
