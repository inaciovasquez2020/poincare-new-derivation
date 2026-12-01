import Poincare.JunctionAccounting
import Mathlib.Tactic

namespace ResidualClosureBridge

universe u

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

variable {E : Type u}

/-- Closure under the three resolution rules of each triangle. -/
def Closed
    (T : E → E → E → Prop)
    (P : E → Prop) : Prop :=
  ∀ a b c, T a b c →
    (P a → P b → P c) ∧
    (P a → P c → P b) ∧
    (P b → P c → P a)

/-- Least triangle-resolution closure of a seed set. -/
def Closure
    (S : E → Prop)
    (T : E → E → E → Prop)
    (e : E) : Prop :=
  ∀ P : E → Prop,
    (∀ x, S x → P x) →
    Closed T P →
    P e

private theorem closure_seed
    (S : E → Prop)
    (T : E → E → E → Prop)
    (e : E)
    (he : S e) :
    Closure S T e := by
  intro P hs hc
  exact hs e he

private theorem closure_closed
    (S : E → Prop)
    (T : E → E → E → Prop) :
    Closed T (Closure S T) := by
  intro a b c ht
  refine ⟨?_, ?_, ?_⟩
  · intro ha hb P hs hc
    exact (hc a b c ht).1
      (ha P hs hc) (hb P hs hc)
  · intro ha hc' P hs hc
    exact (hc a b c ht).2.1
      (ha P hs hc) (hc' P hs hc)
  · intro hb hc' P hs hc
    exact (hc a b c ht).2.2
      (hb P hs hc) (hc' P hs hc)

/-- Old triangle rules: common triangles and removed face. -/
def Old
    (T : E → E → E → Prop)
    (ab ac bc : E)
    (x y z : E) : Prop :=
  T x y z ∨
    (x = ab ∧ y = ac ∧ z = bc)

/-- New triangle rules: common triangles and diagonal faces. -/
def New
    (T : E → E → E → Prop)
    (ad bd cd ae be ce de : E)
    (x y z : E) : Prop :=
  T x y z ∨
    (x = ad ∧ y = ae ∧ z = de) ∨
    (x = bd ∧ y = be ∧ z = de) ∨
    (x = cd ∧ y = ce ∧ z = de)

/--
Exact least-closure transport across a nonzero-residual
2-to-3 patch.

The removed face has no active resolution rule.
The new diagonal resolves exactly when one pair of
opposite spokes is resolved.
-/
theorem exact_move23_closure
    (S : E → Prop)
    (T : E → E → E → Prop)
    (ab ac bc ad bd cd ae be ce de : E)
    (habd : T ab ad bd)
    (hacd : T ac ad cd)
    (hbcd : T bc bd cd)
    (habe : T ab ae be)
    (hace : T ac ae ce)
    (hbce : T bc be ce) :
    let C := Closure S (Old T ab ac bc)
    let D := Closure S (New T ad bd cd ae be ce de)
    let W := (C ad ∧ C ae) ∨
             (C bd ∧ C be) ∨
             (C cd ∧ C ce)
    ¬ C de →
    (∀ x y z, T x y z →
      x ≠ de ∧ y ≠ de ∧ z ≠ de) →
    ad ≠ de → ae ≠ de →
    bd ≠ de → be ≠ de →
    cd ≠ de → ce ≠ de →
    (¬ (C ab ∧ C ac)) →
    (¬ (C ab ∧ C bc)) →
    (¬ (C ac ∧ C bc)) →
    ∀ e, D e ↔ C e ∨ (e = de ∧ W) := by

  intro C D W hde hfresh
  intro had hae hbd hbe hcd hce
  intro hi1 hi2 hi3

  let Q := Closure S T

  have hCc :
      Closed (Old T ab ac bc) C :=
    closure_closed S (Old T ab ac bc)

  have hDc :
      Closed (New T ad bd cd ae be ce de) D :=
    closure_closed S (New T ad bd cd ae be ce de)

  have hQc : Closed T Q :=
    closure_closed S T

  have qToC : ∀ e, Q e → C e := by
    intro e he
    apply he C
    · intro x hx
      exact closure_seed S (Old T ab ac bc) x hx
    · intro x y z ht
      exact hCc x y z (Or.inl ht)

  have qToD : ∀ e, Q e → D e := by
    intro e he
    apply he D
    · intro x hx
      exact closure_seed S
        (New T ad bd cd ae be ce de) x hx
    · intro x y z ht
      exact hDc x y z (Or.inl ht)

  have qOld : Closed (Old T ab ac bc) Q := by
    intro x y z ht
    change T x y z ∨
      (x = ab ∧ y = ac ∧ z = bc) at ht
    rcases ht with ht | ⟨rfl, rfl, rfl⟩
    · exact hQc _ _ _ ht
    · refine ⟨?_, ?_, ?_⟩
      · intro hx hy
        exact (hi1 ⟨qToC _ hx, qToC _ hy⟩).elim
      · intro hx hz
        exact (hi2 ⟨qToC _ hx, qToC _ hz⟩).elim
      · intro hy hz
        exact (hi3 ⟨qToC _ hy, qToC _ hz⟩).elim

  have cToD : ∀ e, C e → D e := by
    intro e he
    apply qToD e
    exact he Q
      (fun x hx => closure_seed S T x hx)
      qOld

  have habd' := hCc ab ad bd (Or.inl habd)
  have hacd' := hCc ac ad cd (Or.inl hacd)
  have hbcd' := hCc bc bd cd (Or.inl hbcd)
  have habe' := hCc ab ae be (Or.inl habe)
  have hace' := hCc ac ae ce (Or.inl hace)
  have hbce' := hCc bc be ce (Or.inl hbce)

  have compat :
      W →
      (C ad ↔ C ae) ∧
      (C bd ↔ C be) ∧
      (C cd ↔ C ce) := by
    intro hw
    change
      (C ad ∧ C ae) ∨
      (C bd ∧ C be) ∨
      (C cd ∧ C ce) at hw
    rcases hw with ha | hb | hc

    · refine ⟨?_, ?_, ?_⟩
      · exact ⟨fun _ => ha.2, fun _ => ha.1⟩
      · constructor
        · intro h
          exact habe'.1
            (habd'.2.2 ha.1 h) ha.2
        · intro h
          exact habd'.1
            (habe'.2.2 ha.2 h) ha.1
      · constructor
        · intro h
          exact hace'.1
            (hacd'.2.2 ha.1 h) ha.2
        · intro h
          exact hacd'.1
            (hace'.2.2 ha.2 h) ha.1

    · refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro h
          exact habe'.2.1
            (habd'.2.2 h hb.1) hb.2
        · intro h
          exact habd'.2.1
            (habe'.2.2 h hb.2) hb.1
      · exact ⟨fun _ => hb.2, fun _ => hb.1⟩
      · constructor
        · intro h
          exact hbce'.1
            (hbcd'.2.2 hb.1 h) hb.2
        · intro h
          exact hbcd'.1
            (hbce'.2.2 hb.2 h) hb.1

    · refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro h
          exact hace'.2.1
            (hacd'.2.2 h hc.1) hc.2
        · intro h
          exact hacd'.2.1
            (hace'.2.2 h hc.2) hc.1
      · constructor
        · intro h
          exact hbce'.2.1
            (hbcd'.2.2 h hc.1) hc.2
        · intro h
          exact hbcd'.2.1
            (hbce'.2.2 h hc.2) hc.1
      · exact ⟨fun _ => hc.2, fun _ => hc.1⟩

  let P : E → Prop :=
    fun e => C e ∨ (e = de ∧ W)

  have same :
      ∀ e, e ≠ de → (P e ↔ C e) := by
    intro e he
    constructor
    · intro hp
      rcases hp with hc | ⟨hEq, hw⟩
      · exact hc
      · exact (he hEq).elim
    · intro hc
      exact Or.inl hc

  have atDiag : P de ↔ W := by
    constructor
    · intro hp
      rcases hp with hc | ⟨_, hw⟩
      · exact (hde hc).elim
      · exact hw
    · intro hw
      exact Or.inr ⟨rfl, hw⟩

  have addedClosed
      (a b : E)
      (ha : a ≠ de)
      (hb : b ≠ de)
      (hw : C a ∧ C b → W)
      (hc : W → (C a ↔ C b)) :
      (P a → P b → P de) ∧
      (P a → P de → P b) ∧
      (P b → P de → P a) := by
    refine ⟨?_, ?_, ?_⟩
    · intro pa pb
      exact atDiag.mpr
        (hw ⟨(same a ha).mp pa,
             (same b hb).mp pb⟩)
    · intro pa pd
      exact (same b hb).mpr
        ((hc (atDiag.mp pd)).mp ((same a ha).mp pa))
    · intro pb pd
      exact (same a ha).mpr
        ((hc (atDiag.mp pd)).mpr ((same b hb).mp pb))

  have pClosed :
      Closed (New T ad bd cd ae be ce de) P := by
    intro x y z ht
    change T x y z ∨
      (x = ad ∧ y = ae ∧ z = de) ∨
      (x = bd ∧ y = be ∧ z = de) ∨
      (x = cd ∧ y = ce ∧ z = de) at ht

    rcases ht with ht |
      ⟨hx, hy, hz⟩ |
      ⟨hx, hy, hz⟩ |
      ⟨hx, hy, hz⟩

    · obtain ⟨hx, hy, hz⟩ := hfresh x y z ht
      have hc := hCc x y z (Or.inl ht)
      refine ⟨?_, ?_, ?_⟩
      · intro px py
        exact Or.inl
          (hc.1 ((same x hx).mp px)
                ((same y hy).mp py))
      · intro px pz
        exact Or.inl
          (hc.2.1 ((same x hx).mp px)
                  ((same z hz).mp pz))
      · intro py pz
        exact Or.inl
          (hc.2.2 ((same y hy).mp py)
                  ((same z hz).mp pz))

    · rw [hx, hy, hz]
      exact addedClosed ad ae had hae
        (fun h => Or.inl h)
        (fun h => (compat h).1)

    · rw [hx, hy, hz]
      exact addedClosed bd be hbd hbe
        (fun h => Or.inr (Or.inl h))
        (fun h => (compat h).2.1)

    · rw [hx, hy, hz]
      exact addedClosed cd ce hcd hce
        (fun h => Or.inr (Or.inr h))
        (fun h => (compat h).2.2)

  have wToD : W → D de := by
    intro hw
    rcases hw with hw | hw | hw

    · have ht :
          New T ad bd cd ae be ce de ad ae de :=
        Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      exact (hDc ad ae de ht).1
        (cToD _ hw.1) (cToD _ hw.2)

    · have ht :
          New T ad bd cd ae be ce de bd be de :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      exact (hDc bd be de ht).1
        (cToD _ hw.1) (cToD _ hw.2)

    · have ht :
          New T ad bd cd ae be ce de cd ce de :=
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      exact (hDc cd ce de ht).1
        (cToD _ hw.1) (cToD _ hw.2)

  intro e
  constructor

  · intro hd
    exact hd P
      (fun x hx =>
        Or.inl (closure_seed S (Old T ab ac bc) x hx))
      pClosed

  · intro hp
    rcases hp with hc | ⟨he, hw⟩
    · exact cToD e hc
    · subst e
      exact wToD hw

end ResidualClosureBridge

#print axioms ResidualClosureBridge.exact_move23_closure
