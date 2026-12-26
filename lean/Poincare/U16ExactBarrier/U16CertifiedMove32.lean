import Poincare.U16ExactBarrier.U16CertifiedMove23

namespace Poincare.U16ExactBarrier

theorem certified_move32_delta
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move32Site)
    (hs : s.LegalIn K)
    (hpost : ClosedTriangulationCore (s.replace K)) :
    PhiSupport (s.replace K) + 4 = PhiSupport K := by
  have hrealized : s.RealizedIn K := hs.1
  rcases hrealized with ⟨⟨τ, hτ, hmatch⟩, _, _⟩
  have hdSupport : s.d ∈ vertexSupport K := by
    rw [mem_vertexSupport_iff]
    simp only [allVerts, List.mem_flatMap]
    exact ⟨τ, hτ, (hmatch s.d).2 (by
      simp [Move32Site.targetTet₀, Tet.verts])⟩
  have heSupport : s.e ∈ vertexSupport K := by
    rw [mem_vertexSupport_iff]
    simp only [allVerts, List.mem_flatMap]
    exact ⟨τ, hτ, (hmatch s.e).2 (by
      simp [Move32Site.targetTet₀, Tet.verts])⟩
  have hdPostSupport :=
    (hcore.move32Site_replace_vertexSupport_mem_iff
      s hs s.d).2 hdSupport
  have hePostSupport :=
    (hcore.move32Site_replace_vertexSupport_mem_iff
      s hs s.e).2 heSupport
  have hdPost :=
    hpost.vertexDegree_ge_four_of_mem_vertexSupport
      hdPostSupport
  have hePost :=
    hpost.vertexDegree_ge_four_of_mem_vertexSupport
      hePostSupport
  rcases hcore.move32Site_replace_vertexDegree_site s hs with
    ⟨_, _, _, hd32, he32⟩
  have hdDef :=
    (vertexDefect_of_degree_add_two
      (s.replace K) K s.d hd32).2.2 hdPost
  have heDef :=
    (vertexDefect_of_degree_add_two
      (s.replace K) K s.e he32).2.2 hePost
  have hb := hcore.move32Site_replace_PhiSupport_balance s hs
  omega

#print axioms certified_move32_delta

end Poincare.U16ExactBarrier
