import Poincare.PhiSupportEulerCount
import Poincare.StabilizedFinitePathDescent

namespace Poincare.U16ExactBarrier

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def initial : Triangulation :=
  { tets := [
    ⟨0, 1, 4, 6⟩,
    ⟨0, 1, 4, 9⟩,
    ⟨0, 1, 6, 14⟩,
    ⟨0, 1, 8, 9⟩,
    ⟨0, 1, 8, 10⟩,
    ⟨0, 1, 10, 14⟩,
    ⟨0, 2, 3, 8⟩,
    ⟨0, 2, 3, 12⟩,
    ⟨0, 2, 8, 9⟩,
    ⟨0, 2, 9, 13⟩,
    ⟨0, 2, 12, 13⟩,
    ⟨0, 3, 5, 12⟩,
    ⟨0, 3, 5, 15⟩,
    ⟨0, 3, 8, 15⟩,
    ⟨0, 4, 6, 7⟩,
    ⟨0, 4, 7, 9⟩,
    ⟨0, 5, 12, 13⟩,
    ⟨0, 5, 13, 15⟩,
    ⟨0, 6, 7, 14⟩,
    ⟨0, 7, 8, 11⟩,
    ⟨0, 7, 8, 15⟩,
    ⟨0, 7, 9, 15⟩,
    ⟨0, 7, 11, 14⟩,
    ⟨0, 8, 10, 11⟩,
    ⟨0, 9, 13, 15⟩,
    ⟨0, 10, 11, 14⟩,
    ⟨1, 2, 5, 7⟩,
    ⟨1, 2, 5, 10⟩,
    ⟨1, 2, 7, 15⟩,
    ⟨1, 2, 9, 10⟩,
    ⟨1, 2, 9, 11⟩,
    ⟨1, 2, 11, 15⟩,
    ⟨1, 3, 4, 9⟩,
    ⟨1, 3, 4, 13⟩,
    ⟨1, 3, 9, 10⟩,
    ⟨1, 3, 10, 14⟩,
    ⟨1, 3, 13, 14⟩,
    ⟨1, 4, 6, 13⟩,
    ⟨1, 5, 7, 8⟩,
    ⟨1, 5, 8, 10⟩,
    ⟨1, 6, 13, 14⟩,
    ⟨1, 7, 8, 15⟩,
    ⟨1, 8, 9, 12⟩,
    ⟨1, 8, 12, 15⟩,
    ⟨1, 9, 11, 12⟩,
    ⟨1, 11, 12, 15⟩,
    ⟨2, 3, 6, 8⟩,
    ⟨2, 3, 6, 11⟩,
    ⟨2, 3, 10, 11⟩,
    ⟨2, 3, 10, 12⟩,
    ⟨2, 4, 5, 10⟩,
    ⟨2, 4, 5, 14⟩,
    ⟨2, 4, 10, 11⟩,
    ⟨2, 4, 11, 15⟩,
    ⟨2, 4, 14, 15⟩,
    ⟨2, 5, 7, 14⟩,
    ⟨2, 6, 8, 9⟩,
    ⟨2, 6, 9, 11⟩,
    ⟨2, 7, 14, 15⟩,
    ⟨2, 9, 10, 13⟩,
    ⟨2, 10, 12, 13⟩,
    ⟨3, 4, 7, 9⟩,
    ⟨3, 4, 7, 12⟩,
    ⟨3, 4, 11, 12⟩,
    ⟨3, 4, 11, 13⟩,
    ⟨3, 5, 6, 11⟩,
    ⟨3, 5, 6, 15⟩,
    ⟨3, 5, 11, 12⟩,
    ⟨3, 6, 8, 15⟩,
    ⟨3, 7, 9, 10⟩,
    ⟨3, 7, 10, 12⟩,
    ⟨3, 10, 11, 14⟩,
    ⟨3, 11, 13, 14⟩,
    ⟨4, 5, 8, 10⟩,
    ⟨4, 5, 8, 13⟩,
    ⟨4, 5, 12, 13⟩,
    ⟨4, 5, 12, 14⟩,
    ⟨4, 6, 7, 12⟩,
    ⟨4, 6, 12, 13⟩,
    ⟨4, 8, 10, 11⟩,
    ⟨4, 8, 11, 13⟩,
    ⟨4, 11, 12, 15⟩,
    ⟨4, 12, 14, 15⟩,
    ⟨5, 6, 9, 11⟩,
    ⟨5, 6, 9, 14⟩,
    ⟨5, 6, 13, 14⟩,
    ⟨5, 6, 13, 15⟩,
    ⟨5, 7, 8, 13⟩,
    ⟨5, 7, 13, 14⟩,
    ⟨5, 9, 11, 12⟩,
    ⟨5, 9, 12, 14⟩,
    ⟨6, 7, 10, 12⟩,
    ⟨6, 7, 10, 15⟩,
    ⟨6, 7, 14, 15⟩,
    ⟨6, 8, 9, 14⟩,
    ⟨6, 8, 14, 15⟩,
    ⟨6, 10, 12, 13⟩,
    ⟨6, 10, 13, 15⟩,
    ⟨7, 8, 11, 13⟩,
    ⟨7, 9, 10, 15⟩,
    ⟨7, 11, 13, 14⟩,
    ⟨8, 9, 12, 14⟩,
    ⟨8, 12, 14, 15⟩,
    ⟨9, 10, 13, 15⟩
  ] }

theorem initial_tet_count :
    initial.tets.length = 104 := by
  decide

theorem initial_vertex_count :
    (vertexSupport initial).length = 16 := by
  decide

theorem initial_phi :
    PhiSupport initial = 352 := by
  decide

theorem initial_supported_degrees :
    (vertexSupport initial).all
      (fun v => vertexDegree initial v == 26) = true := by
  decide

theorem initial_no_degree_four :
    (vertexSupport initial).all
      (fun v => vertexDegree initial v != 4) = true := by
  decide

#print axioms initial_tet_count
#print axioms initial_vertex_count
#print axioms initial_phi
#print axioms initial_supported_degrees
#print axioms initial_no_degree_four

end Poincare.U16ExactBarrier
