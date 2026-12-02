/-!
Global face-cycle filling from the verified ambient transition cocycle.
Append after G2EdgeStarGluingCandidate.lean in its existing CI compilation.
Parent: b554581b5b02da3dfea78f3b446bfce0b9809192. Lean NOT_RUN.
The global simple-connectivity hypothesis is used only in primal cocycle
exactness. The resulting filling is an actual tetrahedron chain modulo two.
-/
namespace Poincare

/-- Every ambient primal cocycle is exact on the represented edges of a
simply connected carrier. -/
theorem g2_ambient_cocycle_exact_candidate
    {K : Triangulation} (hSC : TriangulationRealizationSimplyConnected K)
    (w : Nat → Nat → ZMod 2)
    (hzero : ∀ a, w a a = 0)
    (hsym : ∀ a b, w a b = w b a)
    (htri : ∀ t ∈ K.tets, ∀ a b c : Nat,
      a ∈ t.verts → b ∈ t.verts → c ∈ t.verts →
      w a b + w b c + w c a = 0) :
    ∃ A : Nat → ZMod 2, ∀ t ∈ K.tets, ∀ a b,
      a ∈ t.verts → b ∈ t.verts → w a b = A a + A b := by
  let G : SimpleGraph Nat := {
    Adj := fun a b => a ≠ b ∧ ∃ t ∈ K.tets, a ∈ t.verts ∧ b ∈ t.verts
    symm := by
      intro a b h
      obtain ⟨hne,t,ht,ha,hb⟩ := h
      exact ⟨hne.symm,t,ht,hb,ha⟩
    loopless := ⟨fun a h => h.1 rfl⟩ }
  have hc (a : Nat) (p : G.Walk a a) : g2WalkWeight w p = 0 := by
    rw [g2WalkWeight_eq_sum]
    by_cases hlen : p.length = 0
    · simp [hlen]
    refine g2_closed_primal_walk_pairing_zero_candidate hSC
      w hzero hsym htri p.length (Nat.pos_of_ne_zero hlen) p.getVert ?_ ?_ ?_
    · rw [p.getVert_length, p.getVert_zero]
    · intro k hk
      exact (p.adj_getVert_succ hk).ne
    · intro k hk
      exact (p.adj_getVert_succ hk).2
  obtain ⟨A,hA⟩ := g2_graph_potential_of_closed_walks_candidate G w hsym hc
  refine ⟨A,?_⟩
  intro t ht a b ha hb
  by_cases hab : a = b
  · subst b
    rw [hzero,CharTwo.add_self_eq_zero]
  · exact hA a b ⟨hab,t,ht,ha,hb⟩

/-- A single ambient tetrahedron potential realizes every actual common
face coefficient, without any auxiliary local cycle hypothesis. -/
theorem g2_global_face_potential_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ B : Tet → ZMod 2, ∀ v x y : Nat, v ≠ x → v ≠ y → x ≠ y →
      ∀ τ ρ : Tet, τ ∈ K.tets → ρ ∈ K.tets → τ ≠ ρ →
      v ∈ τ.verts → x ∈ τ.verts → y ∈ τ.verts →
      v ∈ ρ.verts → x ∈ ρ.verts → y ∈ ρ.verts →
      B τ + B ρ = S {v,x,y} := by
  obtain ⟨b,w,hb,hzero,hsym,hw,htri⟩ :=
    g2_face_cycle_transition_cocycle_candidate hcore hM S hS
  obtain ⟨A,hA⟩ := g2_ambient_cocycle_exact_candidate hSC w hzero hsym htri
  let B (t : Tet) : ZMod 2 := b t.v0 t + A t.v0
  have hB (t : Tet) (ht : t ∈ K.tets) (v : Nat) (hv : v ∈ t.verts) :
      B t = b v t + A v := by
    have h0 : t.v0 ∈ t.verts := by simp [Tet.verts]
    have he : b t.v0 t + b v t = A t.v0 + A v :=
      (hw t ht t.v0 v h0 hv).symm.trans (hA t ht t.v0 v h0 hv)
    have hz : B t + (b v t + A v) = 0 := by
      change (b t.v0 t + A t.v0) + (b v t + A v) = 0
      calc
        _ = (b t.v0 t + b v t) + (A t.v0 + A v) := by abel
        _ = 0 := by rw [he,CharTwo.add_self_eq_zero]
    calc
      B t = B t + ((b v t + A v) + (b v t + A v)) := by
        rw [CharTwo.add_self_eq_zero,add_zero]
      _ = (B t + (b v t + A v)) + (b v t + A v) := by abel
      _ = b v t + A v := by rw [hz,zero_add]
  refine ⟨B,?_⟩
  intro v x y hvx hvy hxy τ ρ hτ hρ hne hvτ hxτ hyτ hvρ hxρ hyρ
  rw [hB τ hτ v hvτ,hB ρ hρ v hvρ]
  calc
    _ = (b v τ + b v ρ) + (A v + A v) := by abel
    _ = S {v,x,y} := by
      rw [hb v x y hvx hvy hxy τ ρ hτ hρ hne hvτ hxτ hyτ hvρ hxρ hyρ,
        CharTwo.add_self_eq_zero,add_zero]

/-- Coefficient of the ordinary simplicial tetrahedron boundary at an
unordered face support. The core hypothesis excludes duplicate tetrahedra. -/
def g2ActualTetBoundary (K : Triangulation) (B : Tet → ZMod 2)
    (f : Finset Nat) : ZMod 2 :=
  ((K.tets.filter (fun t => decide (f ⊆ t.verts.toFinset))).map B).sum

/-- Classification-free mod-two face homology closure on a simply
connected closed triangulated topological three-manifold. -/
theorem g2_actual_face_cycle_is_boundary_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ B : Tet → ZMod 2, ∀ f ∈ g2ActualFaces K,
      g2ActualTetBoundary K B f = S f := by
  obtain ⟨B,hB⟩ := g2_global_face_potential_candidate hcore hM hSC S hS
  refine ⟨B,?_⟩
  intro f hf
  obtain ⟨hc,t,ht,hsub⟩ := (g2_mem_actualFaces_iff K f).1 hf
  obtain ⟨v,x,y,hvx,hvy,hxy,hfEq⟩ := Finset.card_eq_three.mp hc
  subst f
  have hnodup : [v,x,y].Nodup := by simp [hvx,hvy,hxy]
  have hv : v ∈ t.verts := List.mem_toFinset.mp (hsub (by simp))
  have hx : x ∈ t.verts := List.mem_toFinset.mp (hsub (by simp))
  have hy : y ∈ t.verts := List.mem_toFinset.mp (hsub (by simp))
  let incident := K.tets.filter (fun τ => v ∈ τ.verts ∧ x ∈ τ.verts ∧ y ∈ τ.verts)
  have hlength : incident.length = 2 := hcore.2.2 v x y hnodup ⟨t,ht,hv,hx,hy⟩
  have hpairwise : incident.Pairwise (fun τ ρ => ¬ SameTetVertices τ ρ) :=
    hcore.2.1.filter _
  have hfilter (τ : Tet) :
      ({v,x,y} : Finset Nat) ⊆ τ.verts.toFinset ↔
      v ∈ τ.verts ∧ x ∈ τ.verts ∧ y ∈ τ.verts := by
    simp [Finset.insert_subset_iff]
  have hboundary : g2ActualTetBoundary K B {v,x,y} = (incident.map B).sum := by
    simp only [g2ActualTetBoundary,hfilter,incident]
  rw [hboundary]
  cases hincident : incident with
  | nil => simp [hincident] at hlength
  | cons τ tail =>
    cases htail : tail with
    | nil => simp [hincident,htail] at hlength
    | cons ρ rest =>
      have hrest : rest = [] := by simpa [hincident,htail] using hlength
      subst rest
      simp only [hincident,htail,List.pairwise_cons,List.mem_singleton,forall_eq] at hpairwise
      have hne : τ ≠ ρ := by
        intro he
        subst ρ
        exact hpairwise.1 (fun a => Iff.rfl)
      have hτData : τ ∈ K.tets ∧ (v ∈ τ.verts ∧ x ∈ τ.verts ∧ y ∈ τ.verts) := by
        simpa [incident] using (show τ ∈ incident by simp [hincident,htail])
      have hρData : ρ ∈ K.tets ∧ (v ∈ ρ.verts ∧ x ∈ ρ.verts ∧ y ∈ ρ.verts) := by
        simpa [incident] using (show ρ ∈ incident by simp [hincident,htail])
      simpa [htail] using hB v x y hvx hvy hxy τ ρ hτData.1 hρData.1 hne
        hτData.2.1 hτData.2.2.1 hτData.2.2.2
        hρData.2.1 hρData.2.2.1 hρData.2.2.2

#print axioms g2_ambient_cocycle_exact_candidate
#print axioms g2_global_face_potential_candidate
#print axioms g2_actual_face_cycle_is_boundary_candidate
end Poincare
