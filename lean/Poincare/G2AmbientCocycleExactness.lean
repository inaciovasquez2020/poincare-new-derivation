import Poincare.G2ClosedPrimalWalk
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Poincare

private def g2WalkWeight {G : SimpleGraph Nat} (w : Nat → Nat → ZMod 2)
    {a b : Nat} (p : G.Walk a b) : ZMod 2 :=
  (p.darts.map (fun d => w d.fst d.snd)).sum

private theorem g2WalkWeight_cons {G : SimpleGraph Nat}
    (w : Nat → Nat → ZMod 2) {a b c : Nat}
    (h : G.Adj a b) (p : G.Walk b c) :
    g2WalkWeight w (.cons h p) = w a b + g2WalkWeight w p := rfl

private theorem g2WalkWeight_append {G : SimpleGraph Nat}
    (w : Nat → Nat → ZMod 2) {a b c : Nat}
    (p : G.Walk a b) (q : G.Walk b c) :
    g2WalkWeight w (p.append q) = g2WalkWeight w p + g2WalkWeight w q := by
  simp [g2WalkWeight, SimpleGraph.Walk.darts_append]

private theorem g2WalkWeight_reverse {G : SimpleGraph Nat}
    (w : Nat → Nat → ZMod 2) (hsym : ∀ a b, w a b = w b a)
    {a b : Nat} (p : G.Walk a b) :
    g2WalkWeight w p.reverse = g2WalkWeight w p := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
      rw [SimpleGraph.Walk.reverse_cons, g2WalkWeight_append, ih,
        g2WalkWeight_cons, g2WalkWeight_cons, hsym b a]
      change g2WalkWeight w p + (w a b + 0) = w a b + g2WalkWeight w p
      abel

private theorem g2WalkWeight_eq_sum {G : SimpleGraph Nat}
    (w : Nat → Nat → ZMod 2) {a b : Nat} (p : G.Walk a b) :
    g2WalkWeight w p = ∑ k ∈ Finset.range p.length,
      w (p.getVert k) (p.getVert (k+1)) := by
  induction p with
  | nil => simp [g2WalkWeight]
  | @cons a b c h p ih =>
      rw [g2WalkWeight_cons, ih, SimpleGraph.Walk.length_cons,
        Finset.sum_range_succ']
      simp only [SimpleGraph.Walk.getVert_zero,
        SimpleGraph.Walk.getVert_cons_succ]
      exact add_comm _ _

/-- Closed-walk cancellation gives a potential on every graph component,
including isolated vertices. There is no assumed graph connectivity. -/
theorem g2_graph_potential_of_closed_walks_candidate
    (G : SimpleGraph Nat) (w : Nat → Nat → ZMod 2)
    (hsym : ∀ a b, w a b = w b a)
    (hclosed : ∀ a (p : G.Walk a a), g2WalkWeight w p = 0) :
    ∃ A : Nat → ZMod 2, ∀ a b, G.Adj a b → w a b = A a + A b := by
  classical
  have hex (a : Nat) : ∃ r, G.Reachable r a := ⟨a, .rfl⟩
  let root (a : Nat) : Nat := Nat.find (hex a)
  have hr (a : Nat) : G.Reachable (root a) a := Nat.find_spec (hex a)
  have hroot (a b : Nat) (h : G.Adj a b) : root a = root b := by
    apply Nat.le_antisymm
    · exact Nat.find_min' (hex a) ((hr b).trans h.symm.reachable)
    · exact Nat.find_min' (hex b) ((hr a).trans h.reachable)
  let path (a : Nat) : G.Walk (root a) a := Classical.choice (hr a)
  let A (a : Nat) : ZMod 2 := g2WalkWeight w (path a)
  refine ⟨A, ?_⟩
  intro a b h
  have he := hroot a b h
  let q : G.Walk (root a) b := (path b).copy he.symm rfl
  have hq : g2WalkWeight w q = A b := by
    simp [q, A, g2WalkWeight]
  let loop : G.Walk (root a) (root a) :=
    (path a).append ((SimpleGraph.Walk.cons h SimpleGraph.Walk.nil).append q.reverse)
  have hz := hclosed (root a) loop
  change g2WalkWeight w ((path a).append
    ((SimpleGraph.Walk.cons h SimpleGraph.Walk.nil).append q.reverse)) = 0 at hz
  rw [g2WalkWeight_append, g2WalkWeight_append, g2WalkWeight_reverse w hsym,
    g2WalkWeight_cons, hq] at hz
  change A a + (w a b + 0 + A b) = 0 at hz
  calc
    w a b = (A a + (w a b + 0 + A b)) + (A a + A b) := by
      symm
      calc
        _ = w a b + ((A a + A a) + (A b + A b)) := by abel
        _ = w a b := by simp only [CharTwo.add_self_eq_zero, add_zero]
    _ = A a + A b := by rw [hz, zero_add]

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

/-- Exactness in the represented edge-coefficient interface, including the reverse inclusion. -/
theorem g2_ambient_cocycle_iff_potential_candidate
    {K : Triangulation} (hSC : TriangulationRealizationSimplyConnected K)
    (w : Nat → Nat → ZMod 2)
    (hzero : ∀ a, w a a = 0)
    (hsym : ∀ a b, w a b = w b a) :
    (∀ t ∈ K.tets, ∀ a b c : Nat,
      a ∈ t.verts → b ∈ t.verts → c ∈ t.verts →
      w a b + w b c + w c a = 0) ↔
    (∃ A : Nat → ZMod 2, ∀ t ∈ K.tets, ∀ a b,
      a ∈ t.verts → b ∈ t.verts → w a b = A a + A b) := by
  constructor
  · exact g2_ambient_cocycle_exact_candidate hSC w hzero hsym
  · rintro ⟨A,hA⟩ t ht a b c ha hb hc
    rw [hA t ht a b ha hb, hA t ht b c hb hc, hA t ht c a hc ha]
    calc
      _ = (A a + A a) + (A b + A b) + (A c + A c) := by abel
      _ = 0 := by simp [CharTwo.add_self_eq_zero]

#print axioms g2_graph_potential_of_closed_walks_candidate
#print axioms g2_ambient_cocycle_exact_candidate
#print axioms g2_ambient_cocycle_iff_potential_candidate
end Poincare
