import Poincare.U16ExactBarrier.U16CertifiedMove41
import Poincare.StabilizedFinitePathDescent

namespace Poincare.U16ExactBarrier

theorem certified_move14_delta
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move41Site)
    (hs : s.LegalIn K) :
    PhiSupport K = PhiSupport (s.replace K) + 8 := by
  exact (certified_move41_delta hcore s hs).symm

theorem certifiedPachnerStep_defect_delta
    {K L : Triangulation}
    (h : CertifiedPachnerStep K L)
    (hL : ClosedTriangulationCore L) :
    PhiSupport L = PhiSupport K + 8 ∨
    PhiSupport L = PhiSupport K + 4 ∨
    PhiSupport L + 4 = PhiSupport K ∨
    PhiSupport L + 8 = PhiSupport K := by
  cases h with
  | move23 hcore s hs =>
      exact Or.inr (Or.inl
        (certified_move23_delta hcore s hs))
  | move32 hcore s hs =>
      exact Or.inr (Or.inr (Or.inl
        (certified_move32_delta hcore s hs hL)))
  | move41 hcore s hs =>
      exact Or.inr (Or.inr (Or.inr
        (certified_move41_delta hcore s hs)))
  | move14 hcore s hs =>
      exact Or.inl (certified_move14_delta hcore s hs)

#print axioms certified_move14_delta
#print axioms certifiedPachnerStep_defect_delta

end Poincare.U16ExactBarrier
