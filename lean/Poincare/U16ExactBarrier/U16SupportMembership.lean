import Poincare.U16ExactBarrier.U16RootSpecialization

namespace Poincare.U16ExactBarrier

theorem initial_lt_mem_support
    {v : Nat} (hv : v < 16) :
    v ∈ vertexSupport initial := by
  rcases initial_support_exact with h | h
  · rw [h]
    exact List.mem_range.mpr hv
  · apply List.mem_toFinset.mp
    rw [h]
    exact List.mem_toFinset.mpr
      (List.mem_range.mpr hv)

#print axioms initial_lt_mem_support

end Poincare.U16ExactBarrier
