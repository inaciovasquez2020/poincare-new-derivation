import Poincare.U16ExactBarrier.U16Initialization
import Poincare.U16ExactBarrier.U16CertifiedStepDelta

namespace Poincare.U16ExactBarrier

def edgeIncidence (K : Triangulation) (a b : Nat) : Nat :=
  (K.tets.filter
    (fun t => t.verts.contains a && t.verts.contains b)).length

def originalEdges : List (Nat × Nat) :=
  (List.range 16).flatMap fun a =>
    ((List.range 16).filter fun b => a < b).map
      fun b => (a,b)

set_option maxRecDepth 4096 in
theorem original_edge_count :
    originalEdges.length = 120 := by
  decide

theorem original_edge_degree_minimum :
    originalEdges.all
      (fun e => 4 ≤ edgeIncidence initial e.1 e.2) = true := by
  decide

theorem original_edge_degree_distribution :
    (List.range 9).map
      (fun d =>
        (originalEdges.filter
          (fun e => edgeIncidence initial e.1 e.2 == d)).length) =
    [0,0,0,0,48,32,16,16,8] := by
  decide

#print axioms original_edge_count
#print axioms original_edge_degree_minimum
#print axioms original_edge_degree_distribution

end Poincare.U16ExactBarrier
