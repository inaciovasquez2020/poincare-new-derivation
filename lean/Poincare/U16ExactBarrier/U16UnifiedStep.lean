import Poincare.U16ExactBarrier.U16Move32Sound
import Poincare.U16ExactBarrier.U16CertifiedStepDelta

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 4000000

theorem certified_step_facet_sound
    {K L : Triangulation}
    (hK : ClosedTriangulationCore K)
    (h : CertifiedPachnerStep K L) :
    ClosedTriangulationCore L ∧
      ∃ k : U16.Kind,
        U16.Move k (facets K) (facets L) ∧
        (PhiSupport L : Int) =
          (PhiSupport K : Int) + U16.delta k := by
  cases h with
  | move23 hc s hs =>
    have hL := hc.move23Site_replace_closedCore s hs
    have hd := certified_move23_delta hc s hs
    refine ⟨hL, U16.Kind.m23,
      move23_facet_sound hc s hs, ?_⟩
    change (PhiSupport (s.replace _) : Int) =
      (PhiSupport _ : Int) + 4
    omega

  | move32 hc s hs =>
    have hL := hc.move32Site_replace_closedCore s hs
    have hd := certified_move32_delta hc s hs hL
    refine ⟨hL, U16.Kind.m32,
      move32_facet_sound hc s hs, ?_⟩
    change (PhiSupport (s.replace _) : Int) =
      (PhiSupport _ : Int) - 4
    omega

  | move41 hc s hs =>
    have hL := hc.move41Site_replace_closedCore s hs
    have hd := certified_move41_delta hc s hs
    refine ⟨hL, U16.Kind.m41,
      move41_facet_sound hs, ?_⟩
    change (PhiSupport (s.replace _) : Int) =
      (PhiSupport _ : Int) - 8
    omega

  | move14 hc s hs =>
    have hd := certified_move41_delta hc s hs
    refine ⟨hc, U16.Kind.m14,
      move14_facet_sound hs, ?_⟩
    change (PhiSupport _ : Int) =
      (PhiSupport (s.replace _) : Int) + 8
    omega

#print axioms certified_step_facet_sound

end Poincare.U16ExactBarrier
