import Std

/- Audit XXV. Standalone count model for the Poincare project.
   Repository reference 561e5091e3a2026379304f8c3bccc69beb43563c.
   The geometric realization of these counts is a separate obligation. -/
namespace Poincare.FirstProfit

structure State where
  t : Int -- tetrahedra
  b : Int -- boundary vertices
  i : Int -- interior vertices

def profit (x : State) := x.t - x.i - 2*x.b + 5

/-- Ordinary one-, two-, and three-face shelling increments. -/
def Step (x y : State) : Prop :=
  y.t = x.t + 1 ∧
    ((y.b = x.b + 1 ∧ y.i = x.i) ∨
     (y.b = x.b ∧ y.i = x.i) ∨
     (y.b = x.b - 1 ∧ y.i = x.i + 1))

/-- For an interior vertex, q counts tetrahedra outside its full star,
    r counts interfaces with the star, s counts pairs glued outside.
    Each exterior tetrahedron meets at most one star face.
    At most two exterior tetrahedra share at most one face in total. -/
def Incidence (n : Int) (x : State) : Prop :=
  0 ≤ x.i ∧ 4 ≤ x.b ∧ x.b + x.i ≤ n ∧
  (0 < x.i → ∃ q r s : Int,
    0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧
    x.t = 2*n - 6 + q ∧
    2*x.b - 4 = 2*n - 6 + 4*q - 2*r - 2*s ∧
    r ≤ q ∧ (q ≤ 2 → s ≤ 1) ∧ (q ≤ 1 → s = 0))

theorem star_gap {n : Int} {x : State} (h : Incidence n x) (hi : 0 < x.i) :
    (x.t = 2*n - 6 ∧ x.i = 1 ∧ x.b = n - 1) ∨ 2*n - 3 ≤ x.t := by
  obtain ⟨_, _, hv, hstar⟩ := h
  obtain ⟨q, r, s, hq, hr, hs, ht, hb, hface, htwo, hone⟩ := hstar hi
  omega

/-- A shelling up to any prefix, stopping at the first positive profit.
    Only the predecessor must have nonpositive profit. -/
inductive Prefix (n : Int) : State → Prop where
  | start (hn : 4 ≤ n) : Prefix n ⟨1,4,0⟩
  | extend {x y : State} (prev : Prefix n x) (prior : profit x ≤ 0)
      (step : Step x y) (inc : Incidence n y) : Prefix n y

theorem prefix_shape {n : Int} {x : State} (h : Prefix n x) :
    (x.i = 0 ∧ profit x ≤ 1 ∧ x.b ≤ n) ∨
    (x.t = 2*n - 6 ∧ x.i = 1 ∧ x.b = n - 1) := by
  induction h with
  | start hn =>
    left
    exact ⟨rfl, by decide, hn⟩
  | @extend x y _ prior step inc ih =>
    have gap := star_gap inc
    have hi := inc.1
    have hv := inc.2.2.1
    unfold Step at step
    unfold profit at prior ih ⊢
    omega

theorem first_profit {n : Int} {x : State} (h : Prefix n x) (hp : 0 < profit x) :
    x.i = 0 ∧ profit x = 1 ∧ x.t = 2*x.b - 4 ∧ x.t ≤ 2*n - 4 := by
  have hs := prefix_shape h
  unfold profit at hs hp ⊢
  omega

theorem interior_edge_count {n e : Int} {x : State} (h : Prefix n x)
    (hp : 0 < profit x) (euler : x.t = e - x.i + x.b - 3) :
    e = x.b - 1 := by
  have hs := first_profit h hp
  omega

def phi (t v : Int) := 4*(t-v)
def g2 (t v : Int) := t-3*v+10

/-- Global changes under the relative cone count equations. -/
theorem dual_descent {n T V T' V' : Int} {x : State}
    (h : Prefix n x) (hp : 0 < profit x)
    (ht : T' - T = 2*x.b - 4 - x.t) (hv : V' - V = 1 - x.i) :
    T' = T ∧ V' = V + 1 ∧ phi T' V' = phi T V - 4 ∧
      g2 T' V' = g2 T V - 3 := by
  have hs := first_profit h hp
  unfold phi g2
  omega

/-- Same transport interface as the closed-core support identities.
    P and P' represent the two support defects in integer arithmetic. -/
theorem support_transport {n T V T' V' P P' : Int} {x : State}
    (h : Prefix n x) (hp : 0 < profit x)
    (ht : T' - T = 2*x.b - 4 - x.t) (hv : V' - V = 1 - x.i)
    (old : P + 4*V = 4*T) (new : P' + 4*V' = 4*T') :
    P' + 4 = P ∧ P' < P := by
  have hd := dual_descent h hp ht hv
  omega

/-- Executable checker for the 1- and 2-face counts in the nine samples.
    The tetrahedron-to-digit extraction is external to Lean. -/
def advance (x : State) (k : Nat) : State :=
  ⟨x.t + 1, if k = 1 then x.b + 1 else x.b, x.i⟩

def run (x : State) : List Nat → State
  | [] => x
  | k :: ks => run (advance x k) ks

def valid (n : Int) (x : State) : List Nat → Bool
  | [] => decide (0 < profit x)
  | k :: ks =>
    decide (profit x ≤ 0 ∧ (k = 1 ∨ k = 2) ∧
      4 ≤ (advance x k).b ∧ (advance x k).b ≤ n) &&
      valid n (advance x k) ks

theorem valid_sound {n : Int} (ks : List Nat) (x : State) (h : Prefix n x)
    (hi : x.i = 0) (ok : valid n x ks = true) :
    Prefix n (run x ks) ∧ 0 < profit (run x ks) := by
  induction ks generalizing x with
  | nil => exact ⟨h, of_decide_eq_true ok⟩
  | cons k ks ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨prior, hk, lo, up⟩, tail⟩ := ok
    have hz : (advance x k).i = 0 := hi
    have inc : Incidence n (advance x k) := by
      refine ⟨by omega, lo, by omega, ?_⟩
      intro hp
      omega
    have step : Step x (advance x k) := by
      rcases hk with h1 | h2
      · simp [Step, advance, h1]
      · simp [Step, advance, h2]
    exact ih _ (.extend h prior step inc) hz tail

def peak (x : State) : List Nat → Int
  | [] => -4 * profit x
  | k :: ks => max (-4 * profit x) (peak (advance x k) ks)

def initial : State := ⟨1,4,0⟩

def Sample (n : Int) (ks : List Nat) (t b m : Int) : Prop :=
  Prefix n (run initial ks) ∧ 0 < profit (run initial ks) ∧
  (run initial ks).t = t ∧ (run initial ks).b = b ∧ peak initial ks = m

theorem sample_of_check {n : Int} {ks : List Nat} {t b m : Int}
    (hn : 4 ≤ n) (ok : valid n initial ks = true)
    (ht : (run initial ks).t = t) (hb : (run initial ks).b = b)
    (hm : peak initial ks = m) : Sample n ks t b m := by
  have hs := valid_sound ks initial (.start hn) rfl ok
  exact ⟨hs.1, hs.2, ht, hb, hm⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem orbit16_4 : Sample 16 [1,1,2,1,2,1,2,1,2,2,2,1,2,2,2] 16 10 16 := by
  apply sample_of_check <;> decide +kernel

theorem orbit16_5 : Sample 16 [1,1,2,1,2,1,2,1,2,1,2,2,2,2,2] 16 10 16 := by
  apply sample_of_check <;> decide +kernel

theorem orbit16_6 : Sample 16 [1,1,2,1,2,1,2,1,2,1,2,2,2,2,2] 16 10 16 := by
  apply sample_of_check <;> decide +kernel

theorem orbit20_3 : Sample 20 [1,1,2,1,2,2,1,2,2,1,1,1,2,2,2,2,1,1,2,1,1,2,1,2,2,2,2] 28 16 16 := by
  apply sample_of_check <;> decide +kernel

theorem orbit20_4 : Sample 20 [1,1,2,1,2,2,1,2,1,2,2,2,2] 14 9 16 := by
  apply sample_of_check <;> decide +kernel

theorem orbit20_5 : Sample 20 [1,1,2,1,2,2,1,2,1,2,2,1,1,2,2,2,2] 18 11 16 := by
  apply sample_of_check <;> decide +kernel

theorem orbit20_6 : Sample 20 [1,1,2,1,2,2,1,2,1,1,2,2,2,2,2] 16 10 16 := by
  apply sample_of_check <;> decide +kernel

theorem orbit20_8 : Sample 20 [1,1,2,1,2,2,1,2,2,1,2,2,2] 14 9 16 := by
  apply sample_of_check <;> decide +kernel

theorem orbit20_10 : Sample 20 [1,1,2,1,1,2,1,2,2,1,1,2,1,2,2,2,2,1,2,2,1,2,2] 24 14 20 := by
  apply sample_of_check <;> decide +kernel

#print axioms star_gap
#print axioms prefix_shape
#print axioms first_profit
#print axioms interior_edge_count
#print axioms dual_descent
#print axioms support_transport
#print axioms valid_sound
#print axioms sample_of_check
#print axioms orbit16_4
#print axioms orbit16_5
#print axioms orbit16_6
#print axioms orbit20_3
#print axioms orbit20_4
#print axioms orbit20_5
#print axioms orbit20_6
#print axioms orbit20_8
#print axioms orbit20_10

end Poincare.FirstProfit

