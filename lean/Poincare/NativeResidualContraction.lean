import Poincare.NativeJunctionCount
import Mathlib.Tactic

namespace Poincare.NativeResidual

open ResidualClosureBridge

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

private theorem closed_closure
    (S : Finset Nat → Prop)
    (T : Finset Nat → Finset Nat → Finset Nat → Prop) :
    Closed T (Closure S T) := by
  intro p q r ht
  refine ⟨?_,?_,?_⟩
  · intro hp hq P hs hc
    exact (hc p q r ht).1
      (hp P hs hc) (hq P hs hc)
  · intro hp hr P hs hc
    exact (hc p q r ht).2.1
      (hp P hs hc) (hr P hs hc)
  · intro hq hr P hs hc
    exact (hc p q r ht).2.2
      (hq P hs hc) (hr P hs hc)

/-- A reverse legal 2-to-3 move along a residual
    diagonal cannot destroy existing resolutions.
    Equality holds precisely when the restored face
    is already closed under the fine resolution. -/
theorem native_residual_diagonal_contraction
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hde : ¬ Resolved (s.replace K) S
      (edge s.d s.e)) :
    let C := Resolved K S
    let D := Resolved (s.replace K) S
    (∀ f, D f → C f) ∧
    ((∀ f, C f ↔ D f) ↔
      FaceClosed D s.a s.b s.c) := by

  let C := Resolved K S
  let D := Resolved (s.replace K) S

  change ¬ D (edge s.d s.e) at hde

  change
    (∀ f, D f → C f) ∧
    ((∀ f, C f ↔ D f) ↔
      FaceClosed D s.a s.b s.c)

  let T := commonRules K s

  let U := New T
    (edge s.a s.d)
    (edge s.b s.d)
    (edge s.c s.d)
    (edge s.a s.e)
    (edge s.b s.e)
    (edge s.c s.e)
    (edge s.d s.e)

  let V := Old T
    (edge s.a s.b)
    (edge s.a s.c)
    (edge s.b s.c)

  let Q := Closure S T

  have hDc : Closed U D :=
    (native_new_closed_iff hc s hl D).mp
      (closed_closure _ _)

  have hCc : Closed V C :=
    (native_old_closed_iff hc s hl C).mp
      (closed_closure _ _)

  have hQc : Closed T Q :=
    closed_closure _ _

  have hseedC (f : Finset Nat) (hf : S f) :
      C f := by
    intro P hs hp
    exact hs f hf

  have hseedD (f : Finset Nat) (hf : S f) :
      D f := by
    intro P hs hp
    exact hs f hf

  have hseedQ (f : Finset Nat) (hf : S f) :
      Q f := by
    intro P hs hp
    exact hs f hf

  have qToD (f : Finset Nat) (hf : Q f) :
      D f :=
    hf D hseedD
      (fun p q r ht =>
        hDc p q r (Or.inl ht))

  have qToC (f : Finset Nat) (hf : Q f) :
      C f :=
    hf C hseedC
      (fun p q r ht =>
        hCc p q r (Or.inl ht))

  have hQde : ¬ Q (edge s.d s.e) :=
    fun hh => hde (qToD _ hh)

  have inert (p q : Finset Nat)
      (ht : U p q (edge s.d s.e)) :
      (Q p → Q q → Q (edge s.d s.e)) ∧
      (Q p → Q (edge s.d s.e) → Q q) ∧
      (Q q → Q (edge s.d s.e) → Q p) := by
    refine ⟨?_,?_,?_⟩
    · intro hp hq
      exact (hde
        ((hDc _ _ _ ht).1
          (qToD _ hp) (qToD _ hq))).elim
    · intro _ hd
      exact (hQde hd).elim
    · intro _ hd
      exact (hQde hd).elim

  have hQfine : Closed U Q := by
    intro p q r ht

    rcases ht with ht |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩

    · exact hQc p q r ht
    · exact inert _ _
        (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
    · exact inert _ _
        (Or.inr (Or.inr
          (Or.inl ⟨rfl,rfl,rfl⟩)))
    · exact inert _ _
        (Or.inr (Or.inr
          (Or.inr ⟨rfl,rfl,rfl⟩)))

  have dToQ (f : Finset Nat) (hf : D f) :
      Q f :=
    hf Q hseedQ
      ((native_new_closed_iff hc s hl Q).mpr
        hQfine)

  have dToC (f : Finset Nat) (hf : D f) :
      C f :=
    qToC f (dToQ f hf)

  refine ⟨dToC,?_⟩

  constructor
  · intro heq

    have hf : FaceClosed C s.a s.b s.c :=
      hCc _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩)

    unfold FaceClosed at hf ⊢
    simpa only [heq] using hf

  · intro hf

    have hDold : Closed V D := by
      intro p q r ht
      rcases ht with ht | ⟨rfl,rfl,rfl⟩
      · exact hDc p q r (Or.inl ht)
      · exact hf

    intro f

    exact ⟨
      fun hh => hh D hseedD
        ((native_old_closed_iff hc s hl D).mpr
          hDold),
      dToC f⟩

/-- Enlarging the resolution closure cannot increase
    the number of fully residual tetrahedra. -/
theorem junctionCount_antitone
    (C D : Finset Nat → Prop)
    (L : List Tet)
    (h : ∀ f, D f → C f) :
    junctionCount C L ≤ junctionCount D L := by

  classical

  induction L with
  | nil =>
      simp [junctionCount]
  | cons t L ih =>

      have hFull :
          FullResidual C t →
          FullResidual D t := by
        intro hf x hx y hy hxy hd
        exact hf x hx y hy hxy
          (h _ hd)

      by_cases hC : FullResidual C t

      · have hD := hFull hC
        simp [junctionCount,hC,hD] at ih ⊢ <;>
          omega

      · by_cases hD : FullResidual D t
        · simp [junctionCount,hC,hD] at ih ⊢ <;>
            omega
        · simpa [junctionCount,hC,hD] using ih

end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.native_residual_diagonal_contraction
#print axioms Poincare.NativeResidual.junctionCount_antitone
