import Poincare.U16ExactBarrier.U16FacetUniqueness

namespace Poincare.U16ExactBarrier

theorem initial_closedCore :
    ClosedTriangulationCore initial := by
  refine ⟨initial_tets_nodup,
    initial_facet_unique, ?_⟩
  intro a b c hd hex
  exact initial_triangle_exact a b c hd hex

#print axioms initial_closedCore

end Poincare.U16ExactBarrier
