import Mathlib

namespace Poincare.G2EstablishedArithmetic

def g2 (v e : ℤ) : ℤ := e - 4*v + 10
def phi (v t : ℤ) : ℤ := 4*(t-v)

theorem potential_decomposition
    (v e t : ℤ) (h : e = v+t) :
    phi v t = 4*g2 v e + 8*v-40 := by
  unfold phi g2
  omega

theorem stellar_insertion_neutral (v e : ℤ) :
    g2 (v+1) (e+4) = g2 v e := by
  unfold g2
  ring

theorem stellar_removal_neutral (v e : ℤ) :
    g2 (v-1) (e-4) = g2 v e := by
  unfold g2
  ring

theorem move23_cost (v e : ℤ) :
    g2 v (e+1) = g2 v e+1 := by
  unfold g2
  ring

theorem move32_cost (v e : ℤ) :
    g2 v (e-1) = g2 v e-1 := by
  unfold g2
  ring

theorem edge_subdivision_cost (v e d : ℤ) :
    g2 (v+1) (e+d+1)-g2 v e = d-3 := by
  unfold g2
  ring

theorem edge_contraction_gain (v e d : ℤ) :
    g2 (v-1) (e-d-1)-g2 v e = 3-d := by
  unfold g2
  ring

theorem weighted_preparation_profit (w d : ℤ) :
    w-d+3 < 0 ↔ w ≤ d-4 := by
  omega

theorem separating_cycle_cost (k m : ℤ) :
    (k-3)+(3-m) = k-m := by
  ring

theorem shellable_ball_tetrahedron_count
    (b i e f t : ℤ)
    (hEuler : (b+i)-(3*b-6+e)+f-t = 1)
    (hIncidence : 2*f = 4*t+(2*b-4)) :
    t = b+e-i-3 := by
  omega

theorem cone_replacement_g2_cost
    (v E b i e : ℤ) :
    g2 (v+1-i) (E-e+b)-g2 v E =
      b+4*i-e-4 := by
  unfold g2
  ring

theorem cone_replacement_phi_cost
    (v t b i e : ℤ) :
    phi (v+1-i) (t-(b+e-i-3)+(2*b-4))
      - phi v t = 4*(b+2*i-e-2) := by
  unfold phi
  ring

theorem cone_g2_cost_in_tetrahedra
    (b i e t : ℤ)
    (h : t = b+e-i-3) :
    b+4*i-e-4 = 2*b+3*i-t-7 := by
  omega

theorem cone_phi_cost_in_tetrahedra
    (b i e t : ℤ)
    (h : t = b+e-i-3) :
    4*(b+2*i-e-2) = 4*(2*b+i-t-5) := by
  omega

theorem cone_joint_strict_descent
    (b t : ℤ) (h : 2*b-4 ≤ t) :
    2*b-t-7 < 0 ∧ 4*(2*b-t-5) < 0 := by
  omega

theorem minimum_vertex_bound
    (n g e : ℤ)
    (hEdge : e = 4*n+g-10)
    (hBound : 9*n+1 < 2*e) :
    n ≤ 2*g-22 := by
  omega

theorem incidence_four_lower_bound
    (n g e t a4 : ℤ)
    (hEdge : e = 4*n+g-10)
    (hEuler : t = e-n)
    (hIncidence : 4*a4+5*(e-a4) ≤ 6*t) :
    2*n-g+10 ≤ a4 := by
  omega

end Poincare.G2EstablishedArithmetic

open Poincare.G2EstablishedArithmetic

#print axioms potential_decomposition
#print axioms stellar_insertion_neutral
#print axioms stellar_removal_neutral
#print axioms move23_cost
#print axioms move32_cost
#print axioms edge_subdivision_cost
#print axioms edge_contraction_gain
#print axioms weighted_preparation_profit
#print axioms separating_cycle_cost
#print axioms shellable_ball_tetrahedron_count
#print axioms cone_replacement_g2_cost
#print axioms cone_replacement_phi_cost
#print axioms cone_g2_cost_in_tetrahedra
#print axioms cone_phi_cost_in_tetrahedra
#print axioms cone_joint_strict_descent
#print axioms minimum_vertex_bound
#print axioms incidence_four_lower_bound
