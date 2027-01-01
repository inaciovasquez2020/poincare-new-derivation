import Poincare.FirstProfit

/- Requires FirstProfit.lean at fadf1044ecb6a7dc4ad385836ee064a1ed663b46.
   These count bounds do not use Incidence or assume a complete graph. -/
namespace Poincare.FirstProfit

def Fits (n : Int) (x : State) : Prop :=
  0 ≤ x.i ∧ 4 ≤ x.b ∧ x.b + x.i ≤ n

theorem profit_identity (n : Int) (x : State) :
    profit x = x.t - (2*n-5) + x.i + 2*(n-x.b-x.i) := by
  unfold profit
  omega

theorem profit_bound {n : Int} {x : State} (h : Fits n x)
    (ht : 2*n-4 ≤ x.t) : 1 + x.i + 2*(n-x.b-x.i) ≤ profit x ∧ 0 < profit x := by
  unfold Fits at h
  have he := profit_identity n x
  omega

theorem last_zero {n : Int} {x : State} (h : Fits n x)
    (ht : x.t = 2*n-5) (hp : profit x ≤ 0) :
    x.b = n ∧ x.i = 0 ∧ profit x = 0 := by
  unfold Fits at h
  unfold profit at hp ⊢
  omega

theorem crossing {x y : State} (step : Step x y)
    (hx : profit x ≤ 0) (hy : 0 < profit y) :
    (y.i = x.i ∧ profit x = 0 ∧ profit y = 1) ∨
    (y.i = x.i + 1 ∧ ((profit x = -1 ∧ profit y = 1) ∨
      (profit x = 0 ∧ profit y = 2))) := by
  unfold Step at step
  unfold profit at hx hy ⊢
  omega

theorem cone_changes {x : State} {T V T' V' : Int}
    (ht : T' - T = 2*x.b - 4 - x.t) (hv : V' - V = 1 - x.i) :
    phi T' V' - phi T V = -4 * profit x ∧
    g2 T' V' - g2 T V = 2*x.i - 2 - profit x := by
  unfold phi g2 profit
  omega

theorem first_crossing_dual_iff {x y : State} {T V T' V' : Int}
    (step : Step x y) (hx : profit x ≤ 0) (hy : 0 < profit y)
    (ht : T' - T = 2*y.b - 4 - y.t) (hv : V' - V = 1 - y.i) :
    phi T' V' < phi T V ∧ (g2 T' V' < g2 T V ↔ y.i ≤ 1) := by
  have hc := crossing step hx hy
  have hd := cone_changes ht hv
  omega

theorem long_ball_dual {n : Int} {x : State} {T V T' V' : Int}
    (hn : 6 ≤ n) (fit : Fits n x) (len : 3*n - 10 ≤ x.t)
    (ht : T' - T = 2*x.b - 4 - x.t) (hv : V' - V = 1 - x.i) :
    phi T' V' < phi T V ∧ g2 T' V' < g2 T V := by
  have hd := cone_changes ht hv
  unfold Fits at fit
  unfold profit at hd
  omega

/-- Each state in the list is a count triple after the initial tetrahedron. -/
inductive Trace (n : Int) : State → List State → State → Prop where
  | done {x : State} (fit : Fits n x) : Trace n x [] x
  | more {x y z : State} {xs : List State} (fit : Fits n x) (step : Step x y)
      (tail : Trace n y xs z) : Trace n x (y :: xs) z

theorem bounded_crossing {n : Int} {x z : State} {xs : List State}
    (h : Trace n x xs z) (start : profit x ≤ 0) (len : 2*n - 4 ≤ z.t) :
    ∃ pre y post, xs = pre ++ y :: post ∧
      (∀ w ∈ pre, profit w ≤ 0) ∧ 0 < profit y ∧ y.t ≤ 2*n - 4 := by
  induction h with
  | done fit =>
    have hp := (profit_bound fit len).2
    omega
  | @more a b c rest fit step _ ih =>
    by_cases pos : 0 < profit b
    · refine ⟨[], b, rest, rfl, by simp, pos, ?_⟩
      have small : a.t < 2*n - 4 := by
        unfold Fits at fit
        unfold profit at start
        omega
      have ht := step.1
      omega
    · obtain ⟨pre, y, post, he, hall, hp, ht⟩ := ih (by omega) len
      refine ⟨b :: pre, y, post, by simp [he], ?_, hp, ht⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · omega
      · exact hall w hmem

/-- A count-level witness for a first crossing that preserves g2.
    The last cone changes the ambient counts by (-3,-1). -/
theorem plateau :
    Trace 6 initial [⟨2,5,0⟩,⟨3,6,0⟩,⟨4,6,0⟩,⟨5,6,0⟩,⟨6,5,1⟩,⟨7,4,2⟩] ⟨7,4,2⟩ ∧
    [initial,⟨2,5,0⟩,⟨3,6,0⟩,⟨4,6,0⟩,⟨5,6,0⟩,⟨6,5,1⟩,⟨7,4,2⟩].map profit =
      [-2,-3,-4,-3,-2,0,2] ∧
    phi 5 5 = phi 8 6 - 8 ∧ g2 5 5 = g2 8 6 := by
  constructor
  · repeat' apply Trace.more
    all_goals first | apply Trace.done | skip
    all_goals simp [Fits, Step, initial]
  · decide

end Poincare.FirstProfit

#print axioms Poincare.FirstProfit.profit_identity
#print axioms Poincare.FirstProfit.profit_bound
#print axioms Poincare.FirstProfit.last_zero
#print axioms Poincare.FirstProfit.crossing
#print axioms Poincare.FirstProfit.cone_changes
#print axioms Poincare.FirstProfit.first_crossing_dual_iff
#print axioms Poincare.FirstProfit.long_ball_dual
#print axioms Poincare.FirstProfit.bounded_crossing
#print axioms Poincare.FirstProfit.plateau
