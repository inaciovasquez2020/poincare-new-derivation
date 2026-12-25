import Poincare.U16ExactBarrier.U16StructuralBase
import Poincare.U16ExactBarrier.U16UnifiedStep
import Poincare.U16ExactBarrier.U16BoundedPath

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 4000000

theorem boundedPath_to_structural
    {L : Triangulation}
    (h : BoundedPath 364 initial L) :
    U16.Bounded
      CertifiedPachnerStep
      (fun K : Triangulation => (PhiSupport K : Int))
      initial L := by
  induction h with
  | refl hcap =>
    exact U16.Bounded.refl
  | snoc hpath hstep hcap ih =>
    apply U16.Bounded.step ih hstep
    exact_mod_cast hcap

theorem initial_structural_path_invariant
    {L : Triangulation}
    (h : BoundedPath 364 initial L) :
    U16.Inv
      (facets initial)
      (fun v => v < 16)
      (facets L)
      (PhiSupport L : Int)
    ∧ (352 : Int) ≤ (PhiSupport L : Int) := by
  apply U16.no_descent
    initial_structural_base
    CertifiedPachnerStep
    ClosedTriangulationCore
    facets
    (fun K : Triangulation => (PhiSupport K : Int))
    initial
  · refine ⟨initial_closedCore, rfl, ?_⟩
    exact_mod_cast initial_phi
  · intro K K' hK hstep
    exact certified_step_facet_sound hK hstep
  · exact boundedPath_to_structural h

theorem initial_cap364_lower_bound
    {L : Triangulation}
    (h : BoundedPath 364 initial L) :
    352 ≤ PhiSupport L := by
  have hl := (initial_structural_path_invariant h).2
  exact_mod_cast hl

theorem initial_cap364_no_descent
    {L : Triangulation}
    (h : BoundedPath 364 initial L) :
    ¬ PhiSupport L < PhiSupport initial := by
  rw [initial_phi]
  exact Nat.not_lt.mpr
    (initial_cap364_lower_bound h)

#print axioms boundedPath_to_structural
#print axioms initial_structural_path_invariant
#print axioms initial_cap364_lower_bound
#print axioms initial_cap364_no_descent

end Poincare.U16ExactBarrier
