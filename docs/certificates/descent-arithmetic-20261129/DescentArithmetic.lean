import Mathlib

namespace Poincare.DescentArithmetic

def Phi (vertices tetrahedra : ℤ) : ℤ :=
  4 * (tetrahedra - vertices)

def EdgePhi (vertices edges : ℤ) : ℤ :=
  4 * (edges - 2 * vertices)

theorem potential_edge_identity
    (v e f t : ℤ)
    (hEuler : v - e + f - t = 0)
    (hFaces : f = 2 * t) :
    Phi v t = EdgePhi v e := by
  unfold Phi EdgePhi
  omega

theorem move14_cost (v t : ℤ) :
    Phi (v + 1) (t + 3) - Phi v t = 8 := by
  unfold Phi
  ring

theorem move23_cost (v t : ℤ) :
    Phi v (t + 1) - Phi v t = 4 := by
  unfold Phi
  ring

theorem move32_cost (v t : ℤ) :
    Phi v (t - 1) - Phi v t = -4 := by
  unfold Phi
  ring

theorem move41_cost (v t : ℤ) :
    Phi (v - 1) (t - 3) - Phi v t = -8 := by
  unfold Phi
  ring

theorem exact_move_accounting
    (a b c d : ℤ) :
    8*a + 4*b - 4*c - 8*d < 0 ↔
      2*d + c ≥ 2*a + b + 1 := by
  omega

theorem single_insertion_deficit
    (v e q r : ℤ) :
    EdgePhi (v+1) (e-r+q) -
      EdgePhi v e = 4*(q-r-2) := by
  unfold EdgePhi
  ring

theorem single_insertion_profit
    (v e q r : ℤ) :
    EdgePhi (v+1) (e-r+q) <
      EdgePhi v e ↔ r ≥ q-1 := by
  unfold EdgePhi
  omega

theorem multiple_insertion_deficit
    (v e s A r : ℤ) :
    EdgePhi (v+s) (e-r+A) -
      EdgePhi v e = 4*(A-r-2*s) := by
  unfold EdgePhi
  ring

theorem multiple_insertion_profit
    (v e s A r : ℤ) :
    EdgePhi (v+s) (e-r+A) <
      EdgePhi v e ↔ r+2*s > A := by
  unfold EdgePhi
  omega

theorem vertex_removal_budget
    (m k : ℤ) :
    4*m - 4*(k-4) - 8 < 0 ↔
      m ≤ k-3 := by
  omega

theorem neutral_edge_replacement :
    (4 : ℤ) - 4 = 0 := by
  norm_num

theorem contraction_exact_cost
    (m i : ℤ) :
    4*i - 4*(m+i-3) - 8 =
      -4*(m-1) := by
  ring

theorem contraction_exact_move_count
    (m i : ℤ) :
    i + (m+i-3) + 1 =
      m + 2*i - 2 := by
  ring

theorem contraction_strict_descent
    (m i : ℤ)
    (hm : 3 ≤ m) :
    4*i - 4*(m+i-3) - 8 < 0 := by
  omega

theorem affordable_preparation
    (c m : ℤ) :
    c-(m-1) < 0 ↔ c ≤ m-2 := by
  omega

theorem first_edge_incidence
    (d b : ℤ) :
    d-b+2 = 3 ↔ b = d-1 := by
  omega

theorem escape_move_cost
    (d : ℤ) :
    2 + (d-2) - 1 = d-1 := by
  ring

theorem neighborly_presentation_count
    (n g : ℤ)
    (h : 2*g =
      (n-1)*(n-2)-2*(3*n-9)) :
    2*g = (n-4)*(n-5) := by
  calc
    2*g = (n-1)*(n-2)-2*(3*n-9) := h
    _ = (n-4)*(n-5) := by ring

theorem potential_nonnegative
    (v t : ℤ)
    (h : 4*v ≤ 4*t) :
    0 ≤ Phi v t := by
  unfold Phi
  omega

theorem potential_zero_count
    (v t : ℤ) :
    Phi v t = 0 ↔ v = t := by
  unfold Phi
  omega

theorem strict_descent_wellFounded :
    WellFounded (fun a b : ℕ => a < b) :=
  Nat.lt_wfRel.wf

theorem bounded_descent
    (p q : ℤ)
    (hp : 0 ≤ p)
    (hq : 0 ≤ q)
    (hstep : q ≤ p-4) :
    q < p := by
  omega

theorem u16_potential_certificate :
    Phi 16 104 = 352 ∧
    Phi 17 104 = 348 ∧
    Phi 17 104 < Phi 16 104 := by
  norm_num [Phi]

theorem u16_edge_certificate :
    EdgePhi 16 120 = 352 ∧
    EdgePhi 17 121 = 348 ∧
    EdgePhi 17 121 < EdgePhi 16 120 := by
  norm_num [EdgePhi]

theorem u16_deficit_certificate :
    (7 : ℤ) - 6 - 2 = -1 := by
  norm_num

end Poincare.DescentArithmetic

#print axioms Poincare.DescentArithmetic.potential_edge_identity
#print axioms Poincare.DescentArithmetic.move14_cost
#print axioms Poincare.DescentArithmetic.move23_cost
#print axioms Poincare.DescentArithmetic.move32_cost
#print axioms Poincare.DescentArithmetic.move41_cost
#print axioms Poincare.DescentArithmetic.exact_move_accounting
#print axioms Poincare.DescentArithmetic.single_insertion_deficit
#print axioms Poincare.DescentArithmetic.single_insertion_profit
#print axioms Poincare.DescentArithmetic.multiple_insertion_deficit
#print axioms Poincare.DescentArithmetic.multiple_insertion_profit
#print axioms Poincare.DescentArithmetic.vertex_removal_budget
#print axioms Poincare.DescentArithmetic.neutral_edge_replacement
#print axioms Poincare.DescentArithmetic.contraction_exact_cost
#print axioms Poincare.DescentArithmetic.contraction_exact_move_count
#print axioms Poincare.DescentArithmetic.contraction_strict_descent
#print axioms Poincare.DescentArithmetic.affordable_preparation
#print axioms Poincare.DescentArithmetic.first_edge_incidence
#print axioms Poincare.DescentArithmetic.escape_move_cost
#print axioms Poincare.DescentArithmetic.neighborly_presentation_count
#print axioms Poincare.DescentArithmetic.potential_nonnegative
#print axioms Poincare.DescentArithmetic.potential_zero_count
#print axioms Poincare.DescentArithmetic.strict_descent_wellFounded
#print axioms Poincare.DescentArithmetic.bounded_descent
#print axioms Poincare.DescentArithmetic.u16_potential_certificate
#print axioms Poincare.DescentArithmetic.u16_edge_certificate
#print axioms Poincare.DescentArithmetic.u16_deficit_certificate
