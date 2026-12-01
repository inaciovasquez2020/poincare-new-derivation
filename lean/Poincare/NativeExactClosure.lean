import Poincare.NativeFaceBridge
import Poincare.ExactResidualClosure
import Mathlib.Tactic

namespace Poincare.NativeResidual

open ResidualClosureBridge

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

/-- Unordered native edge representation. -/
def edge (a b : Nat) : Finset Nat :=
  {a, b}

theorem edge_comm (a b : Nat) :
    edge a b = edge b a := by
  ext v
  simp [edge, or_comm]

def RepEdge
    (K : Triangulation)
    (f : Finset Nat) : Prop :=
  ∃ t ∈ K.tets, ∀ v ∈ f, v ∈ t.verts

def Rules
    (F : Nat → Nat → Nat → Prop)
    (p q r : Finset Nat) : Prop :=
  ∃ x y z : Nat,
    [x,y,z].Nodup ∧ F x y z ∧
    p = edge x y ∧
    q = edge x z ∧
    r = edge y z

def nativeRules (K : Triangulation) :=
  Rules (FaceIn K.tets)

def commonRules
    (K : Triangulation) (s : Move23Site) :=
  Rules (CommonFace K s)

def Resolved
    (K : Triangulation)
    (S : Finset Nat → Prop) :=
  Closure S (nativeRules K)

def FaceClosed
    (P : Finset Nat → Prop)
    (x y z : Nat) : Prop :=
  (P (edge x y) → P (edge x z) → P (edge y z)) ∧
  (P (edge x y) → P (edge y z) → P (edge x z)) ∧
  (P (edge x z) → P (edge y z) → P (edge x y))

private theorem closed_rules_iff
    (F : Nat → Nat → Nat → Prop)
    (P : Finset Nat → Prop) :
    Closed (Rules F) P ↔
      ∀ x y z, [x,y,z].Nodup →
        F x y z → FaceClosed P x y z := by
  constructor
  · intro h x y z hn hf
    exact h _ _ _
      ⟨x,y,z,hn,hf,rfl,rfl,rfl⟩
  · intro h p q r ht
    rcases ht with
      ⟨x,y,z,hn,hf,rfl,rfl,rfl⟩
    exact h x y z hn hf

/-- Triangle resolution is independent of the order
    in which the three vertices are listed. -/
theorem faceClosed_of_same
    (P : Finset Nat → Prop)
    {x y z a b c : Nat}
    (hn : [x,y,z].Nodup)
    (h : SameTripleVertices x y z a b c)
    (hp : FaceClosed P a b c) :
    FaceClosed P x y z := by

  have hxy : x ≠ y := by
    have hh := hn
    simp at hh
    tauto

  have hxz : x ≠ z := by
    have hh := hn
    simp at hh
    tauto

  have hyz : y ≠ z := by
    have hh := hn
    simp at hh
    tauto

  have hx := (h x).mp (Or.inl rfl)
  have hy := (h y).mp (Or.inr (Or.inl rfl))
  have hz := (h z).mp (Or.inr (Or.inr rfl))

  rcases hx with hx | hx | hx <;>
    rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;>
    subst x <;> subst y <;> subst z
  all_goals
    first
    | contradiction
    | (simp only [FaceClosed, edge_comm] at hp ⊢
       tauto)

/-- Old native closure rules are precisely the
    common rules plus the removed triangle. -/
theorem native_old_closed_iff
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (P : Finset Nat → Prop) :
    Closed (nativeRules K) P ↔
      Closed
        (Old (commonRules K s)
          (edge s.a s.b)
          (edge s.a s.c)
          (edge s.b s.c)) P := by

  change Closed (Rules (FaceIn K.tets)) P ↔ _
  rw [closed_rules_iff]

  constructor
  · intro h p q r ht
    rcases ht with ht | ⟨rfl,rfl,rfl⟩
    · rcases ht with
        ⟨x,y,z,hn,hf,rfl,rfl,rfl⟩
      exact h x y z hn
        ((exact_native_move23_face_decomposition
          hc s hl x y z hn).1.mpr (Or.inl hf))
    · have hn : [s.a,s.b,s.c].Nodup := by
        have hd := s.distinct
        simp at hd ⊢
        tauto
      exact h s.a s.b s.c hn
        ((exact_native_move23_face_decomposition
          hc s hl s.a s.b s.c hn).1.mpr
          (Or.inr (fun _ => Iff.rfl)))
  · intro h x y z hn hf
    rcases
      (exact_native_move23_face_decomposition
        hc s hl x y z hn).1.mp hf
      with hh | hh
    · exact h _ _ _
        (Or.inl ⟨x,y,z,hn,hh,rfl,rfl,rfl⟩)
    · exact faceClosed_of_same P hn hh
        (h _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩))

/-- New native closure rules are precisely the
    common rules plus the three new triangles. -/
theorem native_new_closed_iff
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (P : Finset Nat → Prop) :
    Closed (nativeRules (s.replace K)) P ↔
      Closed
        (New (commonRules K s)
          (edge s.a s.d)
          (edge s.b s.d)
          (edge s.c s.d)
          (edge s.a s.e)
          (edge s.b s.e)
          (edge s.c s.e)
          (edge s.d s.e)) P := by

  change
    Closed (Rules (FaceIn (s.replace K).tets)) P ↔ _
  rw [closed_rules_iff]

  have hna : [s.a,s.d,s.e].Nodup := by
    have hd := s.distinct
    simp at hd ⊢
    tauto

  have hnb : [s.b,s.d,s.e].Nodup := by
    have hd := s.distinct
    simp at hd ⊢
    tauto

  have hnc : [s.c,s.d,s.e].Nodup := by
    have hd := s.distinct
    simp at hd ⊢
    tauto

  constructor
  · intro h p q r ht
    rcases ht with ht |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩
    · rcases ht with
        ⟨x,y,z,hn,hf,rfl,rfl,rfl⟩
      exact h x y z hn
        ((exact_native_move23_face_decomposition
          hc s hl x y z hn).2.mpr (Or.inl hf))
    · exact h s.a s.d s.e hna
        ((exact_native_move23_face_decomposition
          hc s hl s.a s.d s.e hna).2.mpr
          (Or.inr (Or.inl (fun _ => Iff.rfl))))
    · exact h s.b s.d s.e hnb
        ((exact_native_move23_face_decomposition
          hc s hl s.b s.d s.e hnb).2.mpr
          (Or.inr (Or.inr (Or.inl
            (fun _ => Iff.rfl)))))
    · exact h s.c s.d s.e hnc
        ((exact_native_move23_face_decomposition
          hc s hl s.c s.d s.e hnc).2.mpr
          (Or.inr (Or.inr (Or.inr
            (fun _ => Iff.rfl)))))
  · intro h x y z hn hf
    rcases
      (exact_native_move23_face_decomposition
        hc s hl x y z hn).2.mp hf
      with hh | hh
    · exact h _ _ _
        (Or.inl ⟨x,y,z,hn,hh,rfl,rfl,rfl⟩)
    · rcases hh with hh | hh | hh
      · exact faceClosed_of_same P hn hh
          (h _ _ _ (Or.inr (Or.inl
            ⟨rfl,rfl,rfl⟩)))
      · exact faceClosed_of_same P hn hh
          (h _ _ _ (Or.inr (Or.inr (Or.inl
            ⟨rfl,rfl,rfl⟩))))
      · exact faceClosed_of_same P hn hh
          (h _ _ _ (Or.inr (Or.inr (Or.inr
            ⟨rfl,rfl,rfl⟩))))

private theorem closure_congr
    (S : Finset Nat → Prop)
    (T U : Finset Nat → Finset Nat →
      Finset Nat → Prop)
    (h : ∀ P, Closed T P ↔ Closed U P)
    (f : Finset Nat) :
    Closure S T f ↔ Closure S U f := by
  constructor
  · intro hf P hs hp
    exact hf P hs ((h P).mpr hp)
  · intro hf P hs hp
    exact hf P hs ((h P).mp hp)

private theorem represented_edges_of_face
    {K : Triangulation}
    {x y z : Nat}
    (hf : FaceIn K.tets x y z) :
    RepEdge K (edge x y) ∧
    RepEdge K (edge x z) ∧
    RepEdge K (edge y z) := by
  rcases hf with ⟨t,ht,hx,hy,hz⟩
  have aux (a b : Nat)
      (ha : a ∈ t.verts)
      (hb : b ∈ t.verts) :
      RepEdge K (edge a b) := by
    refine ⟨t,ht,?_⟩
    intro v hv
    simp [edge] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  exact ⟨aux x y hx hy,
    aux x z hx hz,
    aux y z hy hz⟩

private theorem represented_edges_closed
    (K : Triangulation) :
    Closed (nativeRules K) (RepEdge K) := by
  intro p q r ht
  rcases ht with
    ⟨x,y,z,hn,hf,rfl,rfl,rfl⟩
  obtain ⟨hp,hq,hr⟩ :=
    represented_edges_of_face hf
  exact ⟨fun _ _ => hr,
    fun _ _ => hq,
    fun _ _ => hp⟩

theorem resolved_is_represented
    (K : Triangulation)
    (S : Finset Nat → Prop)
    (hS : ∀ f, S f → RepEdge K f)
    (f : Finset Nat)
    (hf : Resolved K S f) :
    RepEdge K f :=
  hf (RepEdge K) hS
    (represented_edges_closed K)

private theorem common_rules_fresh
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (p q r : Finset Nat)
    (ht : commonRules K s p q r) :
    p ≠ edge s.d s.e ∧
    q ≠ edge s.d s.e ∧
    r ≠ edge s.d s.e := by

  have hde : ¬ RepEdge K (edge s.d s.e) := by
    rintro ⟨t,ht,hh⟩
    exact hl.2.2 t ht
      ⟨hh s.d (by simp [edge]),
       hh s.e (by simp [edge])⟩

  rcases ht with
    ⟨x,y,z,hn,hf,rfl,rfl,rfl⟩

  have hold :=
    (exact_native_move23_face_decomposition
      hc s hl x y z hn).1.mpr (Or.inl hf)

  obtain ⟨hp,hq,hr⟩ :=
    represented_edges_of_face hold

  exact ⟨
    fun he => hde (he ▸ hp),
    fun he => hde (he ▸ hq),
    fun he => hde (he ▸ hr)⟩

/-- Native least-closure transport.
    Seeds are supported in the original triangulation.
    The removed face has no active resolution pair. -/
theorem exact_native_move23_closure
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hS : ∀ f, S f → RepEdge K f) :
    let C := Resolved K S
    let D := Resolved (s.replace K) S
    let W :=
      (C (edge s.a s.d) ∧ C (edge s.a s.e)) ∨
      (C (edge s.b s.d) ∧ C (edge s.b s.e)) ∨
      (C (edge s.c s.d) ∧ C (edge s.c s.e))
    ¬ (C (edge s.a s.b) ∧ C (edge s.a s.c)) →
    ¬ (C (edge s.a s.b) ∧ C (edge s.b s.c)) →
    ¬ (C (edge s.a s.c) ∧ C (edge s.b s.c)) →
    ∀ f, D f ↔ C f ∨
      (f = edge s.d s.e ∧ W) := by

  intro C D W hi1 hi2 hi3

  let T := commonRules K s

  have habd : T (edge s.a s.b)
      (edge s.a s.d) (edge s.b s.d) := by
    refine ⟨s.a,s.b,s.d,?_,?_,rfl,rfl,rfl⟩
    · have hd := s.distinct
      simp at hd ⊢
      tauto
    · simp [CommonFace, BoundaryFace,
        SameTripleVertices]

  have hacd : T (edge s.a s.c)
      (edge s.a s.d) (edge s.c s.d) := by
    refine ⟨s.a,s.c,s.d,?_,?_,rfl,rfl,rfl⟩
    · have hd := s.distinct
      simp at hd ⊢
      tauto
    · simp [CommonFace, BoundaryFace,
        SameTripleVertices]

  have hbcd : T (edge s.b s.c)
      (edge s.b s.d) (edge s.c s.d) := by
    refine ⟨s.b,s.c,s.d,?_,?_,rfl,rfl,rfl⟩
    · have hd := s.distinct
      simp at hd ⊢
      tauto
    · simp [CommonFace, BoundaryFace,
        SameTripleVertices]

  have habe : T (edge s.a s.b)
      (edge s.a s.e) (edge s.b s.e) := by
    refine ⟨s.a,s.b,s.e,?_,?_,rfl,rfl,rfl⟩
    · have hd := s.distinct
      simp at hd ⊢
      tauto
    · simp [CommonFace, BoundaryFace,
        SameTripleVertices]

  have hace : T (edge s.a s.c)
      (edge s.a s.e) (edge s.c s.e) := by
    refine ⟨s.a,s.c,s.e,?_,?_,rfl,rfl,rfl⟩
    · have hd := s.distinct
      simp at hd ⊢
      tauto
    · simp [CommonFace, BoundaryFace,
        SameTripleVertices]

  have hbce : T (edge s.b s.c)
      (edge s.b s.e) (edge s.c s.e) := by
    refine ⟨s.b,s.c,s.e,?_,?_,rfl,rfl,rfl⟩
    · have hd := s.distinct
      simp at hd ⊢
      tauto
    · simp [CommonFace, BoundaryFace,
        SameTripleVertices]

  have hfresh :
      ∀ p q r, T p q r →
        p ≠ edge s.d s.e ∧
        q ≠ edge s.d s.e ∧
        r ≠ edge s.d s.e :=
    common_rules_fresh hc s hl

  have hC (f : Finset Nat) :
      Closure S
        (Old T
          (edge s.a s.b)
          (edge s.a s.c)
          (edge s.b s.c)) f ↔ C f :=
    closure_congr S _ _
      (fun P =>
        (native_old_closed_iff hc s hl P).symm) f

  have hD (f : Finset Nat) :
      Closure S
        (New T
          (edge s.a s.d)
          (edge s.b s.d)
          (edge s.c s.d)
          (edge s.a s.e)
          (edge s.b s.e)
          (edge s.c s.e)
          (edge s.d s.e)) f ↔ D f :=
    closure_congr S _ _
      (fun P =>
        (native_new_closed_iff hc s hl P).symm) f

  have hde : ¬ C (edge s.d s.e) := by
    intro hh
    obtain ⟨t,ht,he⟩ :=
      resolved_is_represented K S hS
        (edge s.d s.e) hh
    exact hl.2.2 t ht
      ⟨he s.d (by simp [edge]),
       he s.e (by simp [edge])⟩

  have hraw :=
    ResidualClosureBridge.exact_move23_closure
      S T
      (edge s.a s.b)
      (edge s.a s.c)
      (edge s.b s.c)
      (edge s.a s.d)
      (edge s.b s.d)
      (edge s.c s.d)
      (edge s.a s.e)
      (edge s.b s.e)
      (edge s.c s.e)
      (edge s.d s.e)
      habd hacd hbcd habe hace hbce
      (fun h => hde ((hC _).mp h))
      hfresh
      (hfresh _ _ _ habd).2.1
      (hfresh _ _ _ habe).2.1
      (hfresh _ _ _ habd).2.2
      (hfresh _ _ _ habe).2.2
      (hfresh _ _ _ hacd).2.2
      (hfresh _ _ _ hace).2.2
      (by simpa only [hC] using hi1)
      (by simpa only [hC] using hi2)
      (by simpa only [hC] using hi3)

  intro f
  have hf := hraw f
  change D f ↔ C f ∨
    (f = edge s.d s.e ∧
      ((C (edge s.a s.d) ∧ C (edge s.a s.e)) ∨
       (C (edge s.b s.d) ∧ C (edge s.b s.e)) ∨
       (C (edge s.c s.d) ∧ C (edge s.c s.e))))
  simpa only [hC,hD] using hf

end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.faceClosed_of_same
#print axioms Poincare.NativeResidual.native_old_closed_iff
#print axioms Poincare.NativeResidual.native_new_closed_iff
#print axioms Poincare.NativeResidual.resolved_is_represented
#print axioms Poincare.NativeResidual.exact_native_move23_closure
