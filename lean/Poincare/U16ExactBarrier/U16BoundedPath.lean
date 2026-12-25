import Poincare.U16ExactBarrier.U16FirstStepObstruction

namespace Poincare.U16ExactBarrier

/-- Every state, including both endpoints, respects the cap. -/
inductive BoundedPath (cap : Nat) :
    Triangulation → Triangulation → Prop where
  | refl (K : Triangulation)
      (hcap : PhiSupport K ≤ cap) :
      BoundedPath cap K K
  | snoc {K L M : Triangulation}
      (hpath : BoundedPath cap K L)
      (hstep : CertifiedPachnerStep L M)
      (hcap : PhiSupport M ≤ cap) :
      BoundedPath cap K M

theorem boundedPath_forget
    {cap : Nat} {K L : Triangulation}
    (h : BoundedPath cap K L) :
    CertifiedPachnerPath K L := by
  induction h with
  | refl _ =>
      exact CertifiedPachnerPath.refl _
  | snoc _ hstep _ ih =>
      exact CertifiedPachnerPath.snoc ih hstep

/-- A one-step invariant yields closure for arbitrary
finite histories, with no restriction on path length. -/
theorem boundedPath_invariant
    {cap : Nat}
    (Inv : Triangulation → Prop)
    (hclosed : ∀ {K L : Triangulation},
      Inv K →
      CertifiedPachnerStep K L →
      PhiSupport L ≤ cap →
      Inv L)
    {K L : Triangulation}
    (hpath : BoundedPath cap K L)
    (hstart : Inv K) :
    Inv L := by
  induction hpath with
  | refl _ =>
      exact hstart
  | snoc _ hstep hcap ih =>
      exact hclosed ih hstep hcap

theorem initial_boundedPath_rigid_below360
    {cap : Nat}
    (hc : cap < 360)
    {L : Triangulation}
    (hpath : BoundedPath cap initial L) :
    L = initial := by
  apply boundedPath_invariant
    (Inv := fun K => K = initial) _ hpath rfl
  intro K M hK hstep hcap
  subst K
  have hd := initial_certified_step_defect hstep
  omega

theorem initial_no_descent_below360
    {cap : Nat}
    (hc : cap < 360)
    {L : Triangulation}
    (hpath : BoundedPath cap initial L) :
    ¬ PhiSupport L < PhiSupport initial := by
  have heq :=
    initial_boundedPath_rigid_below360 hc hpath
  rw [heq]
  omega

/-- The final cap-364 theorem reduces to one-step
closure of an invariant containing the initial state
and excluding all states of smaller defect. -/
theorem cap364_no_descent_of_invariant
    (Inv : Triangulation → Prop)
    (hstart : Inv initial)
    (hclosed : ∀ {K L : Triangulation},
      Inv K →
      CertifiedPachnerStep K L →
      PhiSupport L ≤ 364 →
      Inv L)
    (hlower : ∀ K : Triangulation,
      Inv K → 352 ≤ PhiSupport K)
    {L : Triangulation}
    (hpath : BoundedPath 364 initial L) :
    ¬ PhiSupport L < PhiSupport initial := by
  have hInv :=
    boundedPath_invariant Inv hclosed hpath hstart
  have hlow := hlower L hInv
  rw [initial_phi]
  omega

#print axioms boundedPath_forget
#print axioms boundedPath_invariant
#print axioms initial_boundedPath_rigid_below360
#print axioms initial_no_descent_below360
#print axioms cap364_no_descent_of_invariant

end Poincare.U16ExactBarrier
