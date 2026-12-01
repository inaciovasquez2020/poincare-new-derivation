import Mathlib.Tactic
import Mathlib.GroupTheory.FreeGroup.Basic

namespace Poincare.ReverseObverse

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Generators other than the selected generator. -/
abbrev OtherGenerators (j : α) :=
  {i : α // i ≠ j}

/-- Embed a word that does not use generator j. -/
def embedOther (j : α) :
    FreeGroup (OtherGenerators j) →* FreeGroup α :=
  FreeGroup.map (fun i => i.val)

/-- A relator containing the selected generator
    exactly once in its displayed normal form. -/
def unitMeridian
    (j : α)
    (W : FreeGroup (OtherGenerators j))
    (positive : Bool) : FreeGroup α :=
  if positive then
    FreeGroup.of j * embedOther j W
  else
    (FreeGroup.of j)⁻¹ * embedOther j W

/-- Forward generator replacement. -/
def meridianForward
    (j : α)
    (W : FreeGroup (OtherGenerators j))
    (positive : Bool) :
    FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun i =>
    if i = j then
      unitMeridian j W positive
    else FreeGroup.of i

/-- Explicit inverse generator replacement. -/
def meridianBackward
    (j : α)
    (W : FreeGroup (OtherGenerators j))
    (positive : Bool) :
    FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun i =>
    if i = j then
      if positive then
        FreeGroup.of j * (embedOther j W)⁻¹
      else
        embedOther j W * (FreeGroup.of j)⁻¹
    else FreeGroup.of i

private theorem fixes_other_word
    (j : α)
    (W : FreeGroup (OtherGenerators j))
    (f : FreeGroup α →* FreeGroup α)
    (hf : ∀ i : α, i ≠ j →
      f (FreeGroup.of i) = FreeGroup.of i) :
    f (embedOther j W) = embedOther j W := by

  have he :
      f.comp (embedOther j) = embedOther j := by

    apply FreeGroup.ext_hom
    intro i

    simp only [MonoidHom.comp_apply,
      embedOther, FreeGroup.map.of]

    exact hf i.val i.property

  exact DFunLike.congr_fun he W

/-
The unit-occurrence relator belongs to a free basis.

This proves the actual automorphism and its
two-sided inverse on the entire free group.
-/
set_option maxHeartbeats 2000000 in
theorem unit_occurrence_automorphism
    (j : α)
    (W : FreeGroup (OtherGenerators j))
    (positive : Bool) :
    ∃ e : FreeGroup α ≃* FreeGroup α,
      e (FreeGroup.of j) =
        unitMeridian j W positive ∧
      ∀ i : α, i ≠ j →
        e (FreeGroup.of i) = FreeGroup.of i := by

  let F := meridianForward j W positive
  let B := meridianBackward j W positive

  have hFo :
      ∀ i : α, i ≠ j →
        F (FreeGroup.of i) = FreeGroup.of i := by
    intro i hi
    simp [F, meridianForward, hi]

  have hBo :
      ∀ i : α, i ≠ j →
        B (FreeGroup.of i) = FreeGroup.of i := by
    intro i hi
    simp [B, meridianBackward, hi]

  have hFW :
      F (embedOther j W) = embedOther j W :=
    fixes_other_word j W F hFo

  have hBW :
      B (embedOther j W) = embedOther j W :=
    fixes_other_word j W B hBo

  have hFj :
      F (FreeGroup.of j) =
        unitMeridian j W positive := by
    simp [F, meridianForward]

  have hBj :
      B (FreeGroup.of j) =
        (if positive then
          FreeGroup.of j * (embedOther j W)⁻¹
        else
          embedOther j W * (FreeGroup.of j)⁻¹) := by
    simp [B, meridianBackward]

  have hleft :
      B.comp F = MonoidHom.id (FreeGroup α) := by

    apply FreeGroup.ext_hom
    intro i

    change B (F (FreeGroup.of i)) =
      FreeGroup.of i

    by_cases hi : i = j

    · subst i
      rw [hFj]
      cases positive <;>
        simp [unitMeridian, hBj, hBW] <;> group

    · rw [hFo i hi, hBo i hi]

  have hright :
      F.comp B = MonoidHom.id (FreeGroup α) := by

    apply FreeGroup.ext_hom
    intro i

    change F (B (FreeGroup.of i)) =
      FreeGroup.of i

    by_cases hi : i = j

    · subst i
      rw [hBj]
      cases positive <;>
        simp [hFj, unitMeridian, hFW] <;> group

    · rw [hBo i hi, hFo i hi]

  let e : FreeGroup α ≃* FreeGroup α :=
    {
      toFun := F
      invFun := B
      left_inv := fun w => DFunLike.congr_fun hleft w
      right_inv := fun w => DFunLike.congr_fun hright w
      map_mul' := F.map_mul
    }

  exact ⟨e, hFj, hFo⟩

/-- Exact elimination substitution, for either sign,
    valid in every group. -/
theorem unit_relation_substitution
    {H : Type*} [Group H]
    (v w : H) (positive : Bool) :
    (if positive then v * w else v⁻¹ * w) = 1 ↔
      v = (if positive then w⁻¹ else w) := by

  cases positive with

  | false =>
      change v⁻¹ * w = 1 ↔ v = w
      constructor

      · intro h
        calc
          v = v * (v⁻¹ * w) := by rw [h, mul_one]
          _ = w := by group

      · rintro rfl
        group

  | true =>
      change v * w = 1 ↔ v = w⁻¹
      constructor

      · intro h
        calc
          v = (v * w) * w⁻¹ := by group
          _ = w⁻¹ := by rw [h, one_mul]

      · rintro rfl
        group

private theorem evaluate_other_word
    {H : Type*} [Group H]
    (j : α)
    (W : FreeGroup (OtherGenerators j))
    (f : OtherGenerators j → H)
    (h : FreeGroup α →* H)
    (hh : ∀ i : OtherGenerators j,
      h (FreeGroup.of i.val) = f i) :
    h (embedOther j W) = FreeGroup.lift f W := by

  have he :
      h.comp (embedOther j) = FreeGroup.lift f := by

    apply FreeGroup.ext_hom
    intro i

    simp only [MonoidHom.comp_apply,
      embedOther, FreeGroup.map.of,
      FreeGroup.lift_apply_of]

    exact hh i

  exact DFunLike.congr_fun he W

private theorem evaluate_unit_meridian
    {H : Type*} [Group H]
    (j : α)
    (W : FreeGroup (OtherGenerators j))
    (positive : Bool)
    (h : FreeGroup α →* H) :
    h (unitMeridian j W positive) =
      if positive then
        h (FreeGroup.of j) * h (embedOther j W)
      else
        (h (FreeGroup.of j))⁻¹ * h (embedOther j W) := by

  cases positive <;> simp [unitMeridian]

/-
Universal property of exact elimination.

Every assignment of the remaining generators
extends uniquely to a homomorphism killing
the unit-occurrence relator.

This is not restricted to finite groups.
-/
set_option maxHeartbeats 2000000 in
theorem unit_relator_unique_extension
    {H : Type*} [Group H]
    (j : α)
    (W : FreeGroup (OtherGenerators j))
    (positive : Bool)
    (f : OtherGenerators j → H) :
    ∃! h : FreeGroup α →* H,
      (∀ i : OtherGenerators j,
        h (FreeGroup.of i.val) = f i) ∧
      h (unitMeridian j W positive) = 1 := by

  let w : H := FreeGroup.lift f W

  let value : α → H := fun i =>
    if hi : i = j then
      if positive then w⁻¹ else w
    else f ⟨i, hi⟩

  let h : FreeGroup α →* H :=
    FreeGroup.lift value

  have ho :
      ∀ i : OtherGenerators j,
        h (FreeGroup.of i.val) = f i := by
    intro i
    simp [h, value, i.property]

  have hj :
      h (FreeGroup.of j) =
        (if positive then w⁻¹ else w) := by
    simp [h, value]

  have hW :
      h (embedOther j W) = w :=
    evaluate_other_word j W f h ho

  have hk :
      h (unitMeridian j W positive) = 1 := by

    rw [evaluate_unit_meridian, hW]

    exact (unit_relation_substitution
      (h (FreeGroup.of j)) w positive).2 hj

  refine ⟨h, ⟨ho, hk⟩, ?_⟩

  intro k hkeep

  have kW :
      k (embedOther j W) = w :=
    evaluate_other_word j W f k hkeep.1

  have kr :
      (if positive then
        k (FreeGroup.of j) * w
      else
        (k (FreeGroup.of j))⁻¹ * w) = 1 := by

    have hh := hkeep.2
    rw [evaluate_unit_meridian, kW] at hh
    exact hh

  have kj :
      k (FreeGroup.of j) =
        (if positive then w⁻¹ else w) :=
    (unit_relation_substitution
      (k (FreeGroup.of j)) w positive).1 kr

  apply FreeGroup.ext_hom
  intro i

  by_cases hi : i = j

  · subst i
    exact kj.trans hj.symm

  · exact (hkeep.1 ⟨i, hi⟩).trans
      (ho ⟨i, hi⟩).symm

end

end Poincare.ReverseObverse

#print axioms Poincare.ReverseObverse.unit_occurrence_automorphism
#print axioms Poincare.ReverseObverse.unit_relation_substitution
#print axioms Poincare.ReverseObverse.unit_relator_unique_extension
