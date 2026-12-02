import Poincare.NativeAnchoredGeometry
import Mathlib.Tactic

namespace Poincare.NativeResidual

open ResidualClosureBridge

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

private theorem closure_is_closed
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

/-- Pull back the old closure along the vertex projection.
    Collapsed pairs are treated as trivially resolved. -/
def AnchorLift
    (s : Move41Site)
    (C : Finset Nat → Prop)
    (f : Finset Nat) : Prop :=
  C (f.image (anchorMap s)) ∨
    ∃ v : Nat, f.image (anchorMap s) = {v}

private theorem image_edge
    (g : Nat → Nat) (x y : Nat) :
    (edge x y).image g = edge (g x) (g y) := by
  simp [edge]

private theorem edge_eq_singleton_iff
    (x y : Nat) :
    (∃ v : Nat, edge x y = {v}) ↔ x = y := by
  constructor
  · rintro ⟨v,hv⟩
    have hx : x ∈ ({v} : Finset Nat) := by
      rw [← hv]
      simp [edge]
    have hy : y ∈ ({v} : Finset Nat) := by
      rw [← hv]
      simp [edge]
    exact (Finset.mem_singleton.mp hx).trans
      (Finset.mem_singleton.mp hy).symm
  · intro h
    subst y
    exact ⟨x,by simp [edge]⟩

private theorem lift_pair_iff
    (s : Move41Site)
    (C : Finset Nat → Prop)
    (x y : Nat) :
    AnchorLift s C (edge x y) ↔
      anchorMap s x = anchorMap s y ∨
      C (edge (anchorMap s x) (anchorMap s y)) := by
  unfold AnchorLift
  rw [image_edge,edge_eq_singleton_iff]
  exact or_comm

private theorem image_fixed
    (s : Move41Site)
    (f : Finset Nat)
    (h : s.e ∉ f) :
    f.image (anchorMap s) = f := by

  have hfix (v : Nat) (hv : v ∈ f) :
      anchorMap s v = v := by
    have hve : v ≠ s.e := by
      intro he
      exact h (he ▸ hv)
    simp [anchorMap,hve]

  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hv
    rw [hfix u hu] at he
    exact he ▸ hu
  · intro hv
    exact Finset.mem_image.mpr
      ⟨v,hv,hfix v hv⟩

private theorem seed_avoids_center
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    {f : Finset Nat}
    (hf : RepEdge (s.replace K) f) :
    s.e ∉ f := by
  intro he
  obtain ⟨t,ht,hh⟩ := hf
  apply Move41Site.center_not_mem_vertexSupport_replace hl
  rw [mem_vertexSupport_iff]
  exact List.mem_flatMap.mpr
    ⟨t,ht,hh s.e he⟩

/-- A legal inverse-4-to-1 stabilization with an anchored
    seed preserves all old distinct-pair closure labels,
    resolves the anchor edge, and copies the three old
    anchor labels onto the other new spokes. -/
theorem exact_native_anchored_closure
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hS : ∀ f, S f → RepEdge (s.replace K) f) :
    let C := Resolved (s.replace K) S
    let D := Resolved K
      (fun f => S f ∨ f = edge s.a s.e)
    (∀ x y : Nat,
      x ≠ s.e → y ≠ s.e → x ≠ y →
      (D (edge x y) ↔ C (edge x y))) ∧
    D (edge s.a s.e) ∧
    (∀ u : Nat,
      (u = s.b ∨ u = s.c ∨ u = s.d) →
      (D (edge s.e u) ↔ C (edge s.a u))) := by

  let C := Resolved (s.replace K) S
  let D := Resolved K
    (fun f => S f ∨ f = edge s.a s.e)

  let P := AnchorLift s C

  change
    (∀ x y : Nat,
      x ≠ s.e → y ≠ s.e → x ≠ y →
      (D (edge x y) ↔ C (edge x y))) ∧
    D (edge s.a s.e) ∧
    (∀ u : Nat,
      (u = s.b ∨ u = s.c ∨ u = s.d) →
      (D (edge s.e u) ↔ C (edge s.a u)))

  have hae : s.a ≠ s.e := by
    have hd := s.distinct
    simp at hd
    tauto

  have hCc : Closed
      (nativeRules (s.replace K)) C :=
    closure_is_closed _ _

  have hDc : Closed (nativeRules K) D :=
    closure_is_closed _ _

  have hseedD (f : Finset Nat)
      (hf : S f ∨ f = edge s.a s.e) :
      D f := by
    intro Q hs hc
    exact hs f hf

  have hseedC (f : Finset Nat)
      (hf : S f) :
      C f := by
    intro Q hs hc
    exact hs f hf

  have hOldClosed : Closed
      (nativeRules (s.replace K)) D := by
    intro p q r ht
    rcases ht with
      ⟨x,y,z,hn,hf,rfl,rfl,rfl⟩
    exact hDc _ _ _
      ⟨x,y,z,hn,
        anchored_old_faces_preserved hl hn hf,
        rfl,rfl,rfl⟩

  have hOldToNew (f : Finset Nat) (hf : C f) :
      D f :=
    hf D
      (fun x hx => hseedD x (Or.inl hx))
      hOldClosed

  have hPseed :
      ∀ f,
        (S f ∨ f = edge s.a s.e) → P f := by
    intro f hf
    rcases hf with hf | rfl
    · change C (f.image (anchorMap s)) ∨ _
      left
      rw [image_fixed s f
        (seed_avoids_center hl (hS f hf))]
      exact hseedC f hf
    · exact (lift_pair_iff s C s.a s.e).mpr
        (Or.inl (by simp [anchorMap,hae]))

  have hPclosed : Closed (nativeRules K) P := by
    intro p q r ht
    rcases ht with
      ⟨x,y,z,hn,hf,rfl,rfl,rfl⟩

    change FaceClosed P x y z
    unfold FaceClosed

    simp only [P,lift_pair_iff]

    by_cases hxy : anchorMap s x = anchorMap s y
    · simp [hxy]
    · by_cases hxz : anchorMap s x = anchorMap s z
      · have hyz' : anchorMap s y ≠ anchorMap s z :=
          fun h => hxy (hxz.trans h.symm)
        have hzy' : anchorMap s z ≠ anchorMap s y :=
          Ne.symm hyz'
        simp [hxz, edge_comm, hyz', hzy']
      · by_cases hyz : anchorMap s y = anchorMap s z
        · simp [hyz]
        · have hnodup :
              [anchorMap s x,
               anchorMap s y,
               anchorMap s z].Nodup := by
            simp [hxy,hxz,hyz]
          simp only [hxy,hxz,hyz,false_or]
          exact hCc _ _ _
            ⟨anchorMap s x,
             anchorMap s y,
             anchorMap s z,
             hnodup,
             anchored_face_projection hl hf,
             rfl,rfl,rfl⟩

  have hNewToLift (f : Finset Nat)
      (hf : D f) : P f :=
    hf P hPseed hPclosed

  have hAnchor : D (edge s.a s.e) :=
    hseedD _ (Or.inr rfl)

  refine ⟨?_,hAnchor,?_⟩

  · intro x y hxe hye hxy
    constructor
    · intro hf
      have h := (lift_pair_iff s C x y).mp
        (hNewToLift _ hf)
      simpa [anchorMap,hxe,hye,hxy] using h
    · exact hOldToNew _

  · intro u hu

    have hue : u ≠ s.e := by
      have hd := s.distinct
      simp at hd
      rcases hu with rfl | rfl | rfl <;> tauto

    have hau : s.a ≠ u := by
      have hd := s.distinct
      simp at hd
      rcases hu with rfl | rfl | rfl <;> tauto

    constructor
    · intro hf
      have h := (lift_pair_iff s C s.e u).mp
        (hNewToLift _ hf)
      simpa [anchorMap,hue,hau] using h

    · intro hf
      have hn : [s.a,s.e,u].Nodup := by
        simp [hae,hau,Ne.symm hue]

      have hr :=
        hDc (edge s.a s.e)
          (edge s.a u)
          (edge s.e u)
          ⟨s.a,s.e,u,hn,
            anchored_spoke_face hl u hu,
            rfl,rfl,rfl⟩

      exact hr.1 hAnchor (hOldToNew _ hf)

end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.exact_native_anchored_closure
