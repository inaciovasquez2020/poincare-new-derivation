import Std

namespace Poincare.GlobalTermination

def phi (T V : Int) : Int :=
  4 * (T - V)

/-- Incidence counting supplies T ≥ V. -/
theorem incidence_nonnegative
    (T V : Int)
    (h : 4 * V ≤ 4 * T) :
    0 ≤ phi T V := by
  unfold phi
  omega

/-- First-profit replacement preserves T
    and increases V by exactly one. -/
theorem exact_descent
    (T V T' V' : Int)
    (ht : T' = T)
    (hv : V' = V + 1) :
    phi T' V' = phi T V - 4 := by
  unfold phi
  omega

theorem strict_descent
    (T V T' V' : Int)
    (ht : T' = T)
    (hv : V' = V + 1) :
    phi T' V' < phi T V := by
  have h := exact_descent T V T' V' ht hv
  omega

structure State where
  T : Int
  V : Int
  valid : 4 * V ≤ 4 * T

def Step (x y : State) : Prop :=
  y.T = x.T ∧ y.V = x.V + 1

def rank (x : State) : Nat :=
  Int.toNat (x.T - x.V)

theorem rank_exact (x : State) :
    (rank x : Int) = x.T - x.V := by
  have h : 0 ≤ x.T - x.V := by
    have hv := x.valid
    omega
  unfold rank
  omega

theorem rank_step
    {x y : State}
    (h : Step x y) :
    rank y + 1 = rank x := by
  obtain ⟨ht, hv⟩ := h
  have hx := rank_exact x
  have hy := rank_exact y
  omega

theorem rank_strict
    {x y : State}
    (h : Step x y) :
    rank y < rank x := by
  have hr := rank_step h
  omega

/-- A sequence of exactly n successful replacements. -/
inductive Steps : Nat → State → State → Prop where
  | zero (x : State) : Steps 0 x x
  | succ {n : Nat} {x y z : State} :
      Step x y → Steps n y z → Steps (n + 1) x z

theorem chain_rank
    {n : Nat} {x y : State}
    (h : Steps n x y) :
    rank y + n = rank x := by
  induction h with
  | zero x =>
      simp
  | succ hs _ ih =>
      have hr := rank_step hs
      omega

/-- Maximum number of successful replacements. -/
theorem termination_bound
    {n : Nat} {x y : State}
    (h : Steps n x y) :
    n ≤ rank x := by
  have hr := chain_rank h
  omega

theorem integer_termination_bound
    {n : Nat} {x y : State}
    (h : Steps n x y) :
    (n : Int) ≤ x.T - x.V := by
  have hb := termination_bound h
  have hr := rank_exact x
  omega

/-- Exact complexity after n replacements. -/
theorem chain_phi
    {n : Nat} {x y : State}
    (h : Steps n x y) :
    phi y.T y.V =
      phi x.T x.V - 4 * (n : Int) := by
  have hc := chain_rank h
  have hx := rank_exact x
  have hy := rank_exact y
  unfold phi
  omega

/-- No infinite sequence of successful replacements. -/
theorem no_infinite_descent
    (f : Nat → State)
    (h : ∀ n, Step (f n) (f (n + 1))) :
    False := by
  have hb : ∀ n, rank (f n) + n = rank (f 0) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hs := rank_step (h n)
        omega
  have hc := hb (rank (f 0) + 1)
  omega

/-- Conditional terminal reachability:
    every nonterminal state must admit a legal step. -/
theorem terminal_reachable
    (terminal : State → Prop)
    (escape : ∀ x, ¬ terminal x →
      ∃ y, Step x y)
    (x : State) :
    ∃ n y, Steps n x y ∧ terminal y := by
  classical
  by_cases ht : terminal x
  · exact ⟨0, x, Steps.zero x, ht⟩
  · obtain ⟨y, hs⟩ := escape x ht
    obtain ⟨n, z, hz, hterminal⟩ :=
      terminal_reachable terminal escape y
    exact ⟨n + 1, z, Steps.succ hs hz, hterminal⟩
termination_by rank x
decreasing_by
  exact rank_strict hs

/-- Terminal reachability with an explicit finite bound. -/
theorem bounded_terminal_reachable
    (terminal : State → Prop)
    (escape : ∀ x, ¬ terminal x →
      ∃ y, Step x y)
    (x : State) :
    ∃ n y, Steps n x y ∧ terminal y ∧
      (n : Int) ≤ x.T - x.V := by
  obtain ⟨n, y, hs, ht⟩ :=
    terminal_reachable terminal escape x
  exact ⟨n, y, hs, ht, integer_termination_bound hs⟩

#print axioms incidence_nonnegative
#print axioms exact_descent
#print axioms strict_descent
#print axioms rank_exact
#print axioms rank_step
#print axioms rank_strict
#print axioms chain_rank
#print axioms termination_bound
#print axioms integer_termination_bound
#print axioms chain_phi
#print axioms no_infinite_descent
#print axioms terminal_reachable
#print axioms bounded_terminal_reachable

end Poincare.GlobalTermination
