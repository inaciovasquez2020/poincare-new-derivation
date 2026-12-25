import Poincare.Move2332LocalEscapeCriterion

namespace Poincare.U16ExactBarrier

theorem certified_move23_delta
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move23Site)
    (hs : s.LegalIn K) :
    PhiSupport (s.replace K) = PhiSupport K + 4 := by
  have hrealized : s.RealizedIn K := hs.1
  rcases hrealized with
    ⟨⟨τd, hτd, hτdMatch⟩,
      ⟨τe, hτe, hτeMatch⟩⟩
  have hdSupport : s.d ∈ vertexSupport K := by
    rw [mem_vertexSupport_iff]
    simp only [allVerts, List.mem_flatMap]
    exact ⟨τd, hτd, (hτdMatch s.d).2 (by
      simp [Move23Site.leftTet, Tet.verts])⟩
  have heSupport : s.e ∈ vertexSupport K := by
    rw [mem_vertexSupport_iff]
    simp only [allVerts, List.mem_flatMap]
    exact ⟨τe, hτe, (hτeMatch s.e).2 (by
      simp [Move23Site.rightTet, Tet.verts])⟩
  have hd0 :=
    hcore.vertexDegree_ge_four_of_mem_vertexSupport hdSupport
  have he0 :=
    hcore.vertexDegree_ge_four_of_mem_vertexSupport heSupport
  rcases s.replace_vertexDegree_site K hs with
    ⟨_, _, _, hd23, he23⟩
  have hdDef :=
    (vertexDefect_of_degree_add_two
      K (s.replace K) s.d hd23).2.2 hd0
  have heDef :=
    (vertexDefect_of_degree_add_two
      K (s.replace K) s.e he23).2.2 he0
  have hb := s.replace_PhiSupport_balance K hs
  omega

#print axioms certified_move23_delta

end Poincare.U16ExactBarrier
