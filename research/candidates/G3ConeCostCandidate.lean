import Poincare.PhiSupportEulerCount
import Mathlib.Tactic

namespace Poincare

/-- Arithmetic consequence of the Euler and incidence identities for a
triangulated ball with spherical boundary. These count hypotheses are
explicit; this theorem does not construct a ball or a replacement. -/
theorem g3_ball_tetrahedron_count
    (b i e eb fb fi t : ℤ)
    (hEuler : b + i - (eb + e) + (fb + fi) - t = 1)
    (hBoundaryEdges : eb = 3 * b - 6)
    (hBoundaryFaces : fb = 2 * b - 4)
    (hIncidence : 4 * t = 2 * fi + fb) :
    t = b + e - i - 3 := by
  omega

/-- Exact signed support-defect change for actual closed cores with the
tetrahedron and vertex counts of a compatible fresh-cone replacement.
The topological realization of those counts is a separate obligation. -/
theorem g3_cone_replacement_PhiSupport_delta
    {K L : Triangulation}
    (hK : ClosedTriangulationCore K)
    (hL : ClosedTriangulationCore L)
    (b i e t : ℤ)
    (hBall : t = b + e - i - 3)
    (hT : (L.tets.length : ℤ) =
      (K.tets.length : ℤ) - t + (2 * b - 4))
    (hV : ((vertexSupport L).length : ℤ) =
      ((vertexSupport K).length : ℤ) - i + 1) :
    (PhiSupport L : ℤ) - (PhiSupport K : ℤ) =
      4 * (b - e + 2 * i - 2) := by
  have hK' : (PhiSupport K : ℤ) +
      4 * ((vertexSupport K).length : ℤ) = 4 * (K.tets.length : ℤ) := by
    exact_mod_cast hK.PhiSupport_add_four_mul_vertices_eq_four_mul_tets
  have hL' : (PhiSupport L : ℤ) +
      4 * ((vertexSupport L).length : ℤ) = 4 * (L.tets.length : ℤ) := by
    exact_mod_cast hL.PhiSupport_add_four_mul_vertices_eq_four_mul_tets
  omega

/-- Exact profitability criterion, in the actual repository potential. -/
theorem g3_cone_replacement_profit_iff
    {K L : Triangulation}
    (hK : ClosedTriangulationCore K)
    (hL : ClosedTriangulationCore L)
    (b i e t : ℤ)
    (hBall : t = b + e - i - 3)
    (hT : (L.tets.length : ℤ) =
      (K.tets.length : ℤ) - t + (2 * b - 4))
    (hV : ((vertexSupport L).length : ℤ) =
      ((vertexSupport K).length : ℤ) - i + 1) :
    PhiSupport L < PhiSupport K ↔ e ≥ b + 2 * i - 1 := by
  have h := g3_cone_replacement_PhiSupport_delta hK hL b i e t hBall hT hV
  omega

/-- The edge and tetrahedron thresholds agree under the ball count identity. -/
theorem g3_cone_profit_threshold_equivalence
    (b i e t : ℤ) (hBall : t = b + e - i - 3) :
    e ≥ b + 2 * i - 1 ↔ t ≥ 2 * b + i - 4 := by
  omega

end Poincare

#print axioms Poincare.g3_ball_tetrahedron_count
#print axioms Poincare.g3_cone_replacement_PhiSupport_delta
#print axioms Poincare.g3_cone_replacement_profit_iff
#print axioms Poincare.g3_cone_profit_threshold_equivalence
