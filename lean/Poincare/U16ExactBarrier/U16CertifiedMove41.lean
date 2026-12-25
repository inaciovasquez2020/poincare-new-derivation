import Poincare.U16ExactBarrier.U16CertifiedMove32
import Poincare.Move41TopologyPreservingDescent

namespace Poincare.U16ExactBarrier

theorem certified_move41_delta
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move41Site)
    (hs : s.LegalIn K) :
    PhiSupport (s.replace K) + 8 = PhiSupport K := by
  have hpost := hcore.move41Site_replace_closedCore s hs
  have houter := hcore.move41Site_replace_outer_vertexDegree s hs
  have hcenter := hcore.move41Site_center_vertexDegree_eq_four s hs
  have hb := hcore.move41Site_replace_PhiSupport_balance s hs
  have outerSupport (v : Nat) (hv : v ∈ s.targetTet.verts) :
      v ∈ vertexSupport (s.replace K) := by
    rw [mem_vertexSupport_iff]
    simp only [allVerts, List.mem_flatMap]
    exact ⟨s.targetTet, by simp [Move41Site.replace], hv⟩
  have drop {v : Nat}
      (hv : v ∈ s.targetTet.verts)
      (hd : vertexDegree K v =
        vertexDegree (s.replace K) v + 2) :
      vertexDefect K v =
        vertexDefect (s.replace K) v + 2 := by
    exact
      (vertexDefect_of_degree_add_two
        (s.replace K) K v hd).2.2
        (hpost.vertexDegree_ge_four_of_mem_vertexSupport
          (outerSupport v hv))
  have ha := drop
    (by simp [Move41Site.targetTet, Tet.verts])
    houter.1
  have hb' := drop
    (by simp [Move41Site.targetTet, Tet.verts])
    houter.2.1
  have hc := drop
    (by simp [Move41Site.targetTet, Tet.verts])
    houter.2.2.1
  have hd := drop
    (by simp [Move41Site.targetTet, Tet.verts])
    houter.2.2.2
  have hcenterDefect : vertexDefect K s.e = 0 := by
    simp [vertexDefect, targetDegree, hcenter]
  rw [hcenterDefect] at hb
  omega

#print axioms certified_move41_delta

end Poincare.U16ExactBarrier
