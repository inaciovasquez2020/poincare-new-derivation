import Poincare.Move2332InitialEscapeSeed

namespace Poincare
namespace CycleJoinEscapeCandidate

/- Candidate for issue #168. The full parametric closed-core proof is NOT
   supplied here. The parametric local seed construction, a concrete 4,4
   closed-core witness, and the certified path wrapper are targeted separately. -/

private def m : Move23Site where
  a := 0
  b := 1
  c := 2
  d := 3
  e := 4
  distinct := by decide

private def first : Move32Site := move2332FirstMove32 m 5
private def second : Move32Site := move2332SecondMove32 m 6

private def patch (R : List Tet) : Triangulation :=
  { tets := [m.leftTet, m.rightTet, first.targetTet₀, first.targetTet₁,
      second.targetTet₀, second.targetTet₁] ++ R }

private theorem unchanged (R : List Tet) :
    m.unchangedTets (patch R) =
      [first.targetTet₀, first.targetTet₁, second.targetTet₀,
        second.targetTet₁] ++ R := by rfl

private theorem residual (R : List Tet) :
    move2332FirstResidual (patch R) m 5 =
      [second.targetTet₀, second.targetTet₁] ++ R := by rfl

private def AvoidPairs (R : List Tet) : Prop :=
  ∀ t ∈ R,
    ¬ (3 ∈ t.verts ∧ 4 ∈ t.verts) ∧
    ¬ (1 ∈ t.verts ∧ 2 ∈ t.verts) ∧
    ¬ (0 ∈ t.verts ∧ 2 ∈ t.verts)

private theorem empty_filter (R : List Tet) (p : Tet → Prop)
    [DecidablePred p] (h : ∀ t ∈ R, ¬ p t) : R.filter p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  obtain ⟨hm, hp⟩ := List.mem_filter.mp ht
  exact h t hm (of_decide_eq_true hp)

private def localSeed (R : List Tet) (hR : AvoidPairs R) :
    Move2332InitialEscapeSeed (patch R) m where
  x := 5
  y := 6
  distinct := by decide
  realized := by
    exact ⟨⟨m.leftTet, by simp [patch], fun _ => Iff.rfl⟩,
      ⟨m.rightTet, by simp [patch], fun _ => Iff.rfl⟩⟩
  sharedFace := by
    have hz := empty_filter R (fun t =>
      0 ∈ t.verts ∧ 1 ∈ t.verts ∧ 2 ∈ t.verts)
      (fun t ht h => (hR t ht).2.1 h.2)
    change (([m.leftTet, m.rightTet, first.targetTet₀, first.targetTet₁,
      second.targetTet₀, second.targetTet₁] ++ R).filter (fun t =>
        0 ∈ t.verts ∧ 1 ∈ t.verts ∧ 2 ∈ t.verts)).length = 2
    rw [List.filter_append, hz]
    rfl
  newEdgeAbsent := by
    intro t ht
    change t ∈ [m.leftTet, m.rightTet, first.targetTet₀, first.targetTet₁,
      second.targetTet₀, second.targetTet₁] ++ R at ht
    rcases List.mem_append.mp ht with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · exact (hR t h).1
  firstTarget₀ := by
    refine ⟨first.targetTet₀, ?_, fun _ => Iff.rfl⟩
    rw [unchanged]
    simp
  firstTarget₁ := by
    refine ⟨first.targetTet₁, ?_, fun _ => Iff.rfl⟩
    rw [unchanged]
    simp
  firstSharedEdge := by
    have hz := empty_filter R (fun t => 1 ∈ t.verts ∧ 2 ∈ t.verts)
      (fun t ht => (hR t ht).2.1)
    rw [unchanged]
    change (([first.targetTet₀, first.targetTet₁, second.targetTet₀,
      second.targetTet₁] ++ R).filter (fun t =>
        1 ∈ t.verts ∧ 2 ∈ t.verts)).length = 2
    rw [List.filter_append, hz]
    rfl
  firstSourceFaceAbsent := by
    intro t ht
    rw [unchanged] at ht
    rcases List.mem_append.mp ht with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    · intro hbad
      exact (hR t h).1 hbad.2
  secondTarget₀ := by
    refine ⟨second.targetTet₀, ?_, fun _ => Iff.rfl⟩
    rw [residual]
    simp
  secondTarget₁ := by
    refine ⟨second.targetTet₁, ?_, fun _ => Iff.rfl⟩
    rw [residual]
    simp
  secondSharedEdge := by
    have hz := empty_filter R (fun t => 0 ∈ t.verts ∧ 2 ∈ t.verts)
      (fun t ht => (hR t ht).2.2)
    rw [residual]
    change (([second.targetTet₀, second.targetTet₁] ++ R).filter
      (fun t => 0 ∈ t.verts ∧ 2 ∈ t.verts)).length = 2
    rw [List.filter_append, hz]
    rfl
  secondSourceFaceAbsent := by
    intro t ht
    rw [residual] at ht
    rcases List.mem_append.mp ht with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> decide
    · intro hbad
      exact (hR t h).1 hbad.2

/- The tail paths contain exactly the remaining edges of the two cycles.
   r = p - 4 and s = q - 4. A: 5,1,0,6,even extras,5.
   B: 3,2,4,7,odd extras,3. All seven patch labels are fixed. -/
private def pathEdges (a : Nat) : List Nat → Nat → List (Nat × Nat)
  | [], b => [(a,b)]
  | x :: xs, b => (a,x) :: pathEdges x xs b

private theorem pathEdges_avoid (z : Nat) (xs : List Nat) :
    ∀ a b : Nat, a ≠ z → b ≠ z →
      (∀ x ∈ xs, x ≠ z) →
      ∀ e ∈ pathEdges a xs b, e.1 ≠ z ∧ e.2 ≠ z := by
  induction xs with
  | nil =>
    intro a b ha hb _ e he
    simp [pathEdges] at he
    subst e
    exact ⟨ha, hb⟩
  | cons x xs ih =>
    intro a b ha hb hxs e he
    have hx := hxs x (by simp)
    have htail : ∀ y ∈ xs, y ≠ z := fun y hy => hxs y (by simp [hy])
    simp only [pathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨ha, hx⟩
    · exact ih x b hx hb htail e he

private def aHead : List (Nat × Nat) := [(0,1),(5,1),(0,6)]
private def bHead : List (Nat × Nat) := [(2,3),(2,4)]
private def aTail (r : Nat) : List (Nat × Nat) :=
  pathEdges 6 ((List.range r).map (fun i => 2*i+8)) 5
private def bTail (s : Nat) : List (Nat × Nat) :=
  (4,7) :: pathEdges 7 ((List.range s).map (fun i => 2*i+9)) 3

private theorem aTail_avoid (r z : Nat) (hz : z ≤ 4) :
    ∀ e ∈ aTail r, e.1 ≠ z ∧ e.2 ≠ z := by
  apply pathEdges_avoid z _ 6 5 (by omega) (by omega)
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  omega

private theorem aAll_avoid (r z : Nat) (hz : z = 2 ∨ z = 3 ∨ z = 4) :
    ∀ e ∈ aHead ++ aTail r, e.1 ≠ z ∧ e.2 ≠ z := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · simp [aHead] at h
    rcases h with rfl | rfl | rfl <;> omega
  · exact aTail_avoid r z (by omega) e h

private theorem bTail_avoid (s z : Nat) (hz : z ≤ 2) :
    ∀ e ∈ bTail s, e.1 ≠ z ∧ e.2 ≠ z := by
  intro e he
  change e ∈ (4,7) :: pathEdges 7 ((List.range s).map (fun i => 2*i+9)) 3 at he
  rcases List.mem_cons.mp he with rfl | he
  · omega
  · apply pathEdges_avoid z _ 7 3 (by omega) (by omega) _ e he
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    omega

private theorem bTail_no34 (s : Nat) :
    ∀ e ∈ bTail s, ¬ ((3 = e.1 ∨ 3 = e.2) ∧ (4 = e.1 ∨ 4 = e.2)) := by
  intro e he
  change e ∈ (4,7) :: pathEdges 7 ((List.range s).map (fun i => 2*i+9)) 3 at he
  rcases List.mem_cons.mp he with rfl | he
  · decide
  · have h := pathEdges_avoid 4 ((List.range s).map (fun i => 2*i+9))
        7 3 (by decide) (by decide) (by
          intro x hx
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
          omega) e he
    omega

private def joinTet (e f : Nat × Nat) : Tet := ⟨e.1,e.2,f.1,f.2⟩
private def rest (r s : Nat) : List Tet :=
  ((aTail r).flatMap fun e => bHead.map (joinTet e)) ++
  ((aHead ++ aTail r).flatMap fun e => (bTail s).map (joinTet e))

private theorem rest_avoids (r s : Nat) : AvoidPairs (rest r s) := by
  intro t ht
  change t ∈ ((aTail r).flatMap fun e => bHead.map (joinTet e)) ++
    ((aHead ++ aTail r).flatMap fun e => (bTail s).map (joinTet e)) at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    have h0 := aTail_avoid r 0 (by decide) a ha
    have h1 := aTail_avoid r 1 (by decide) a ha
    have h3 := aTail_avoid r 3 (by decide) a ha
    have h4 := aTail_avoid r 4 (by decide) a ha
    simp [bHead] at hb
    rcases hb with rfl | rfl <;>
      simp only [joinTet, Tet.verts, List.mem_cons, List.not_mem_nil, or_false] <;>
      omega
  · obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    have h2 := aAll_avoid r 2 (by decide) a ha
    have h3 := aAll_avoid r 3 (by decide) a ha
    have h4 := aAll_avoid r 4 (by decide) a ha
    have hb2 := bTail_avoid s 2 (by decide) b hb
    have hb34 := bTail_no34 s b hb
    simp only [joinTet, Tet.verts, List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- The represented facets are C_(r+4) * C_(s+4), with the six patch
    tetrahedron records first. Record order/orientation is intentional. -/
def cycleJoin (r s : Nat) : Triangulation := patch (rest r s)

/-- Parameter-uniform, explicit local escape seed. No core assumption. -/
def cycleJoin_seed (r s : Nat) :
    Move2332InitialEscapeSeed (cycleJoin r s) m :=
  localSeed (rest r s) (rest_avoids r s)

/-- Exact certified descent for each parameter pair, conditional ONLY on
    closed-core validity of this literal cycle-join representation. -/
theorem cycleJoin_escape (r s : Nat) (hc : ClosedTriangulationCore (cycleJoin r s)) :
    ∃ L : Triangulation, ClosedTriangulationCore L ∧
      Nonempty (triangulationTopologicalGeometricCarrier (cycleJoin r s) ≃ₜ triangulationTopologicalGeometricCarrier L) ∧
      PhiSupport L + 4 = PhiSupport (cycleJoin r s) := by
  let K := cycleJoin r s
  let seed := cycleJoin_seed r s
  let f := move2332FirstMove32 m seed.x
  let g := move2332SecondMove32 m seed.y
  have h23 := seed.move23_legal
  have h32 := seed.firstMove32_legal
  have hg := seed.move32s_legal.2.2
  have hc1 := hc.move23Site_replace_closedCore m h23
  have hc2 := hc1.move32Site_replace_closedCore f h32
  have hc3 := hc2.move32Site_replace_closedCore g hg
  refine ⟨g.replace (f.replace (m.replace K)), hc3, ?_, ?_⟩
  · exact ⟨(hc.move23GeometricCarrierHomeomorph m h23).trans
      ((hc1.move32GeometricCarrierHomeomorph f h32).trans
        (hc2.move32GeometricCarrierHomeomorph g hg))⟩
  · exact move2332Block_PhiSupport_add_four_eq hc m h23 f h32 hc1 g hg hc2 hc3

private theorem cycleJoin44_tets : (cycleJoin 0 0).tets =
    [⟨0,1,2,3⟩,⟨0,1,2,4⟩,⟨5,3,1,2⟩,⟨5,4,1,2⟩,
     ⟨6,3,0,2⟩,⟨6,4,0,2⟩,⟨6,5,2,3⟩,⟨6,5,2,4⟩,
     ⟨0,1,4,7⟩,⟨0,1,7,3⟩,⟨5,1,4,7⟩,⟨5,1,7,3⟩,
     ⟨0,6,4,7⟩,⟨0,6,7,3⟩,⟨6,5,4,7⟩,⟨6,5,7,3⟩] := by rfl

/-- Nonvacuity: literal 4,4 fixture, not an assumed core. -/
theorem cycleJoin44_closedCore : ClosedTriangulationCore (cycleJoin 0 0) := by
  constructor
  · intro t ht
    rw [cycleJoin44_tets] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · rw [cycleJoin44_tets]
    decide
  · intro a b c habc hrep
    obtain ⟨t, ht, ha, hb, hc⟩ := hrep
    rw [cycleJoin44_tets] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Tet.verts] at ha hb hc <;>
      rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num at habc <;> decide

theorem cycleJoin44_escape :
    ∃ L : Triangulation, ClosedTriangulationCore L ∧
      Nonempty (triangulationTopologicalGeometricCarrier (cycleJoin 0 0) ≃ₜ triangulationTopologicalGeometricCarrier L) ∧
      PhiSupport L + 4 = PhiSupport (cycleJoin 0 0) :=
  cycleJoin_escape 0 0 cycleJoin44_closedCore

#print axioms cycleJoin_seed
#print axioms cycleJoin_escape
#print axioms cycleJoin44_closedCore
#print axioms cycleJoin44_escape


set_option maxHeartbeats 800000

/- Append inside the already verified CycleJoinEscapeCandidate namespace.
   All results below are candidates until the Mac kernel accepts them. -/
private def edgeSet (e : Nat × Nat) : Finset Nat := {e.1, e.2}
private def pathSets (a : Nat) (xs : List Nat) (b : Nat) : List (Finset Nat) :=
  (pathEdges a xs b).map edgeSet

private theorem pathSets_avoid (a b z : Nat) (xs : List Nat)
    (ha : a ≠ z) (hb : b ≠ z) (hx : ∀ x ∈ xs, x ≠ z) :
    ∀ E ∈ pathSets a xs b, z ∉ E := by
  intro E hE
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hE
  have h := pathEdges_avoid z xs a b ha hb hx e he
  simp [edgeSet, Ne.symm h.1, Ne.symm h.2]

private theorem pathSets_valid (xs : List Nat) : ∀ a b : Nat,
    (a :: (xs ++ [b])).Nodup →
    (pathSets a xs b).Nodup ∧ ∀ E ∈ pathSets a xs b, E.card = 2 := by
  induction xs with
  | nil =>
    intro a b hn
    have hab : a ≠ b := by simpa [List.nodup_cons] using hn
    refine ⟨by simp [pathSets, pathEdges], ?_⟩
    intro E hE
    have he : E = ({a,b} : Finset Nat) := by simpa [pathSets, pathEdges, edgeSet] using hE
    rw [he, Finset.card_pair hab]
  | cons x xs ih =>
    intro a b hn
    have hn' : (a :: x :: (xs ++ [b])).Nodup := hn
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hn'
    have hax : a ≠ x := fun h => ha (by simp [h])
    have hab : a ≠ b := fun h => ha (by simp [h])
    have hav : ∀ y ∈ xs, y ≠ a := by
      intro y hy h
      subst y
      exact ha (by simp [hy])
    have hrest := ih x b htail
    change (({a,x} : Finset Nat) :: pathSets x xs b).Nodup ∧
      ∀ E ∈ (({a,x} : Finset Nat) :: pathSets x xs b), E.card = 2
    refine ⟨List.nodup_cons.mpr ⟨?_, hrest.1⟩, ?_⟩
    · intro h
      exact pathSets_avoid x b a xs hax.symm hab.symm hav _ h (by simp)
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact Finset.card_pair hax
      · exact hrest.2 E hE

private def degree (L : List (Finset Nat)) (z : Nat) : Nat :=
  (L.filter (fun E => decide (z ∈ E))).length

private theorem pathSets_degree (xs : List Nat) : ∀ a b z : Nat,
    (a :: (xs ++ [b])).Nodup →
    degree (pathSets a xs b) z =
      (if z = a then 1 else 0) + (if z = b then 1 else 0) +
        2 * (if z ∈ xs then 1 else 0) := by
  induction xs with
  | nil =>
    intro a b z hn
    have hab : a ≠ b := by simpa [List.nodup_cons] using hn
    by_cases ha : z = a <;> by_cases hb : z = b <;>
      simp_all [degree, pathSets, pathEdges, edgeSet] <;> omega
  | cons x xs ih =>
    intro a b z hn
    have hn' : (a :: x :: (xs ++ [b])).Nodup := hn
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hn'
    have hax : a ≠ x := fun h => ha (by simp [h])
    have hxnot : x ∉ xs := by
      intro h
      exact (List.nodup_cons.mp htail).1 (by simp [h])
    have hrec := ih x b z htail
    have hstep : degree (pathSets a (x :: xs) b) z =
        (if z ∈ ({a,x} : Finset Nat) then 1 else 0) + degree (pathSets x xs b) z := by
      change ((({a,x} : Finset Nat) :: pathSets x xs b).filter
        (fun E => decide (z ∈ E))).length = _
      by_cases hz : z ∈ ({a,x} : Finset Nat) <;> simp [hz, degree, List.filter_cons] <;> omega
    rw [hstep, hrec]
    by_cases hza : z = a <;> by_cases hzx : z = x <;> by_cases hzs : z ∈ xs <;>
      simp_all <;> omega

private theorem cycleSets_valid (a x y : Nat) (xs : List Nat)
    (hn : (a :: x :: y :: xs).Nodup) :
    (pathSets a (x :: y :: xs) a).Nodup ∧
    (∀ E ∈ pathSets a (x :: y :: xs) a, E.card = 2) ∧
    ∀ z, degree (pathSets a (x :: y :: xs) a) z =
      if z ∈ a :: x :: y :: xs then 2 else 0 := by
  obtain ⟨ha, htail⟩ := List.nodup_cons.mp hn
  have hxa : x ≠ a := fun h => ha (by simp [h])
  have hya : y ≠ a := fun h => ha (by simp [h])
  have hxy : x ≠ y := fun h => (List.nodup_cons.mp htail).1 (by simp [h])
  have hxs : ∀ z ∈ xs, z ≠ a := by
    intro z hz h
    subst z
    exact ha (by simp [hz])
  have hxn : x ∉ xs := by
    intro h
    exact (List.nodup_cons.mp htail).1 (by simp [h])
  have hpath : (x :: ((y :: xs) ++ [a])).Nodup := by
    change ((x :: y :: xs) ++ [a]).Nodup
    refine List.nodup_append.mpr ⟨htail, by simp, ?_⟩
    intro z hz w hw
    have hw' : w = a := by simpa using hw
    subst w
    intro h
    subst z
    exact ha hz
  have hp := pathSets_valid (y :: xs) x a hpath
  have hnot : ({a,x} : Finset Nat) ∉ pathSets x (y :: xs) a := by
    intro h
    change ({a,x} : Finset Nat) ∈ ({x,y} : Finset Nat) :: pathSets y xs a at h
    rcases List.mem_cons.mp h with h | h
    · have hm : a ∈ ({a,x} : Finset Nat) := by simp
      rw [h] at hm
      simp [hxa.symm, hya.symm] at hm
    · have hxavoid : ∀ z ∈ xs, z ≠ x := by
        intro z hz hzx
        subst z
        exact hxn hz
      exact pathSets_avoid y a x xs hxy.symm hxa.symm hxavoid _ h (by simp)
  change (({a,x} : Finset Nat) :: pathSets x (y :: xs) a).Nodup ∧
    (∀ E ∈ (({a,x} : Finset Nat) :: pathSets x (y :: xs) a), E.card = 2) ∧ _
  refine ⟨List.nodup_cons.mpr ⟨hnot, hp.1⟩, ?_, ?_⟩
  · intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact Finset.card_pair hxa.symm
    · exact hp.2 E hE
  · intro z
    have hstep : degree (pathSets a (x :: y :: xs) a) z =
        (if z ∈ ({a,x} : Finset Nat) then 1 else 0) + degree (pathSets x (y :: xs) a) z := by
      change ((({a,x} : Finset Nat) :: pathSets x (y :: xs) a).filter
        (fun E => decide (z ∈ E))).length = _
      by_cases hz : z ∈ ({a,x} : Finset Nat) <;> simp [hz, degree, List.filter_cons] <;> omega
    rw [hstep, pathSets_degree (y :: xs) x a z hpath]
    by_cases hza : z = a <;> by_cases hzx : z = x <;> by_cases hzs : z ∈ y :: xs
    all_goals simp_all [List.mem_cons] <;> omega

private def ae (r : Nat) : List (Finset Nat) := (aHead ++ aTail r).map edgeSet
private def be (s : Nat) : List (Finset Nat) := (bHead ++ bTail s).map edgeSet
private def aExtra (r : Nat) := (List.range r).map (fun i => 2*i+8)
private def bExtra (s : Nat) := (List.range s).map (fun i => 2*i+9)
private def aVertices (r : Nat) := 5 :: 1 :: 0 :: 6 :: aExtra r
private def bVertices (s : Nat) := 3 :: 2 :: 4 :: 7 :: bExtra s

private theorem aExtra_nodup (r : Nat) : (aExtra r).Nodup := by
  unfold aExtra
  exact List.Nodup.map (f := fun i : Nat => 2*i+8) (by
    intro i j h
    change 2*i+8 = 2*j+8 at h
    omega) (List.nodup_range (n := r))
private theorem bExtra_nodup (s : Nat) : (bExtra s).Nodup := by
  unfold bExtra
  exact List.Nodup.map (f := fun i : Nat => 2*i+9) (by
    intro i j h
    change 2*i+9 = 2*j+9 at h
    omega) (List.nodup_range (n := s))

private theorem aExtra_large {r z : Nat} (hz : z ∈ aExtra r) : 8 ≤ z ∧ z % 2 = 0 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  omega
private theorem bExtra_large {s z : Nat} (hz : z ∈ bExtra s) : 9 ≤ z ∧ z % 2 = 1 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  omega

private theorem aVertices_nodup (r : Nat) : (aVertices r).Nodup := by
  have h0 : 0 ∉ aExtra r := fun h => by have := aExtra_large h; omega
  have h1 : 1 ∉ aExtra r := fun h => by have := aExtra_large h; omega
  have h5 : 5 ∉ aExtra r := fun h => by have := aExtra_large h; omega
  have h6 : 6 ∉ aExtra r := fun h => by have := aExtra_large h; omega
  simp [aVertices, List.nodup_cons, h0, h1, h5, h6, aExtra_nodup]
private theorem bVertices_nodup (s : Nat) : (bVertices s).Nodup := by
  have h2 : 2 ∉ bExtra s := fun h => by have := bExtra_large h; omega
  have h3 : 3 ∉ bExtra s := fun h => by have := bExtra_large h; omega
  have h4 : 4 ∉ bExtra s := fun h => by have := bExtra_large h; omega
  have h7 : 7 ∉ bExtra s := fun h => by have := bExtra_large h; omega
  simp [bVertices, List.nodup_cons, h2, h3, h4, h7, bExtra_nodup]

private theorem ae_perm (r : Nat) : (ae r).Perm (pathSets 5 (1 :: 0 :: 6 :: aExtra r) 5) := by
  change (({0,1} : Finset Nat) :: {5,1} :: {0,6} :: pathSets 6 (aExtra r) 5).Perm
    ({5,1} :: {1,0} :: {0,6} :: pathSets 6 (aExtra r) 5)
  have h : ({1,0} : Finset Nat) = {0,1} := by decide
  rw [h]
  exact List.Perm.swap _ _ _
private theorem be_eq (s : Nat) : be s = pathSets 3 (2 :: 4 :: 7 :: bExtra s) 3 := by
  change ({2,3} : Finset Nat) :: {2,4} :: {4,7} :: pathSets 7 (bExtra s) 3 =
    {3,2} :: {2,4} :: {4,7} :: pathSets 7 (bExtra s) 3
  have h : ({2,3} : Finset Nat) = {3,2} := by decide
  rw [h]

private theorem ae_valid (r : Nat) : (ae r).Nodup ∧
    (∀ E ∈ ae r, E.card = 2) ∧ ∀ z, degree (ae r) z = if z ∈ aVertices r then 2 else 0 := by
  have h := cycleSets_valid 5 1 0 (6 :: aExtra r) (aVertices_nodup r)
  have hp := ae_perm r
  refine ⟨hp.symm.nodup h.1, fun E hE => h.2.1 E (hp.mem_iff.mp hE), ?_⟩
  intro z
  exact ((hp.filter (fun E => decide (z ∈ E))).length_eq).trans (h.2.2 z)
private theorem be_valid (s : Nat) : (be s).Nodup ∧
    (∀ E ∈ be s, E.card = 2) ∧ ∀ z, degree (be s) z = if z ∈ bVertices s then 2 else 0 := by
  rw [be_eq]
  exact cycleSets_valid 3 2 4 (7 :: bExtra s) (bVertices_nodup s)

private theorem vertices_disjoint (r s z : Nat) (ha : z ∈ aVertices r)
    (hb : z ∈ bVertices s) : False := by
  simp only [aVertices, bVertices, List.mem_cons] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | ha <;>
    rcases hb with h | h | h | h | hb
  all_goals try have hla := aExtra_large ha
  all_goals try have hlb := bExtra_large hb
  all_goals omega

private theorem mem_vertices_of_mem_edge {L : List (Finset Nat)} {V : List Nat}
    (h : ∀ z, degree L z = if z ∈ V then 2 else 0)
    {E : Finset Nat} (hE : E ∈ L) {z : Nat} (hz : z ∈ E) : z ∈ V := by
  have hm : E ∈ L.filter (fun F => decide (z ∈ F)) := by simp [hE,hz]
  have hp := List.length_pos_iff_exists_mem.mpr ⟨E,hm⟩
  change 0 < degree L z at hp
  rw [h] at hp
  by_contra hn
  simp [hn] at hp

private def grid (A B : List (Finset Nat)) : List (Finset Nat) :=
  A.flatMap (fun E => B.map (fun F => E ∪ F))

private theorem grid_append_right (A B C : List (Finset Nat)) :
    (grid A (B ++ C)).Perm (grid A B ++ grid A C) := by
  induction A with
  | nil => simp [grid]
  | cons E A ih =>
    simp only [grid, List.flatMap_cons, List.map_append] at ih ⊢
    have h := List.Perm.append_left ((B.map (fun F => E ∪ F)) ++ (C.map (fun F => E ∪ F))) ih
    refine h.trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

private def supportSet (t : Tet) : Finset Nat := t.verts.toFinset

private theorem support_joinTet (e f : Nat × Nat) :
    supportSet (joinTet e f) = edgeSet e ∪ edgeSet f := by
  ext z
  simp [supportSet, joinTet, Tet.verts, edgeSet] <;> tauto

private theorem map_grid (A B : List (Nat × Nat)) :
    ((A.flatMap fun e => B.map (joinTet e)).map supportSet) =
      grid (A.map edgeSet) (B.map edgeSet) := by
  simp [grid, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, support_joinTet]

private theorem support_perm (r s : Nat) :
    ((cycleJoin r s).tets.map supportSet).Perm (grid (ae r) (be s)) := by
  let AH := aHead.map edgeSet
  let AT := (aTail r).map edgeSet
  let BH := bHead.map edgeSet
  let BT := (bTail s).map edgeSet
  have hpatch : [m.leftTet, m.rightTet, first.targetTet₀, first.targetTet₁,
      second.targetTet₀, second.targetTet₁].map supportSet = grid AH BH := by decide
  have heq : (cycleJoin r s).tets.map supportSet = grid AH BH ++ grid AT BH ++ grid (AH ++ AT) BT := by
    simp only [cycleJoin, patch, rest, List.map_append, map_grid, hpatch, AH, AT, BH, BT, List.append_assoc]
  rw [heq]
  have hA : ae r = AH ++ AT := by simp [ae, AH, AT]
  have hB : be s = BH ++ BT := by simp [be, BH, BT]
  rw [hA, hB]
  simpa [grid, List.flatMap_append] using (grid_append_right (AH ++ AT) BH BT).symm

private theorem grid_mem {A B : List (Finset Nat)} {T : Finset Nat} :
    T ∈ grid A B ↔ ∃ E ∈ A, ∃ F ∈ B, T = E ∪ F := by
  constructor
  · intro h
    obtain ⟨E,hE,h⟩ := List.mem_flatMap.mp h
    obtain ⟨F,hF,heq⟩ := List.mem_map.mp h
    exact ⟨E,hE,F,hF,heq.symm⟩
  · rintro ⟨E,hE,F,hF,rfl⟩
    exact List.mem_flatMap.mpr ⟨E,hE,List.mem_map.mpr ⟨F,hF,rfl⟩⟩

private theorem grid_nodup (A B : List (Finset Nat))
    (ha : A.Nodup) (hb : B.Nodup)
    (hdis : ∀ E ∈ A, ∀ F ∈ B, ∀ z ∈ E, z ∉ F) : (grid A B).Nodup := by
  have hinj : ∀ E ∈ A, ∀ E' ∈ A, ∀ F ∈ B, ∀ F' ∈ B,
      E ∪ F = E' ∪ F' → E = E' ∧ F = F' := by
    intro E hE E' hE' F hF F' hF' h
    have e1 : E ⊆ E' := by
      intro z hz
      have hm : z ∈ E' ∪ F' := by
        rw [← h]
        exact Finset.mem_union_left F hz
      exact (Finset.mem_union.mp hm).resolve_right (hdis E hE F' hF' z hz)
    have e2 : E' ⊆ E := by
      intro z hz
      have hm : z ∈ E ∪ F := by
        rw [h]
        exact Finset.mem_union_left F' hz
      exact (Finset.mem_union.mp hm).resolve_right (hdis E' hE' F hF z hz)
    have f1 : F ⊆ F' := by
      intro z hz
      have hm : z ∈ E' ∪ F' := by
        rw [← h]
        exact Finset.mem_union_right E hz
      exact (Finset.mem_union.mp hm).resolve_left (fun he => hdis E' hE' F hF z he hz)
    have f2 : F' ⊆ F := by
      intro z hz
      have hm : z ∈ E ∪ F := by
        rw [h]
        exact Finset.mem_union_right E' hz
      exact (Finset.mem_union.mp hm).resolve_left (fun he => hdis E hE F' hF' z he hz)
    exact ⟨le_antisymm e1 e2, le_antisymm f1 f2⟩
  change List.Pairwise (· ≠ ·) (grid A B)
  rw [grid, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro E hE
    rw [List.pairwise_map]
    exact (List.Pairwise.imp_of_mem (fun hF hF' hne heq => hne (hinj E hE E hE _ hF _ hF' heq).2) hb)
  · exact (List.Pairwise.imp_of_mem (fun hE hE' hne => by
      intro T hT U hU heq
      obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hT
      obtain ⟨F',hF',rfl⟩ := List.mem_map.mp hU
      exact hne (hinj _ hE _ hE' _ hF _ hF' heq).1) ha)

private theorem grid_filter_length (A B : List (Finset Nat)) (P Q R : Finset Nat → Bool)
    (h : ∀ E ∈ A, ∀ F ∈ B, R (E ∪ F) = (P E && Q F)) :
    ((grid A B).filter R).length = (A.filter P).length * (B.filter Q).length := by
  induction A with
  | nil => simp [grid]
  | cons E A ih =>
    have htail := ih (fun E' hE' F hF => h E' (by simp [hE']) F hF)
    have hhead : ((B.map (fun F => E ∪ F)).filter R).length =
        if P E then (B.filter Q).length else 0 := by
      rw [List.filter_map, List.length_map]
      have heq : B.filter (fun F => R (E ∪ F)) = B.filter (fun F => P E && Q F) :=
        List.filter_congr (fun F hF => h E (by simp) F hF)
      change (B.filter (fun F => R (E ∪ F))).length = _
      rw [heq]
      cases he : P E <;> simp [he]
    change (((B.map fun F => E ∪ F) ++ grid A B).filter R).length = _
    rw [List.filter_append, List.length_append, hhead, htail]
    cases he : P E <;> simp [he, Nat.add_mul, Nat.add_comm]

private theorem edge_contains_count (L : List (Finset Nat)) (V : List Nat)
    (hn : L.Nodup) (hc : ∀ E ∈ L, E.card = 2)
    (hd : ∀ z, degree L z = if z ∈ V then 2 else 0)
    (F E : Finset Nat) (he : E ∈ L) (hf : F ⊆ E) :
    (F.card = 1 → (L.filter (fun G => decide (F ⊆ G))).length = 2) ∧
    (F.card = 2 → (L.filter (fun G => decide (F ⊆ G))).length = 1) := by
  constructor
  · intro hcard
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp hcard
    have hz : z ∈ E := hf (by simp)
    have hv := mem_vertices_of_mem_edge hd he hz
    simpa [degree, hv] using hd z
  · intro hcard
    have hFE : F = E := Finset.eq_of_subset_of_card_le hf (by rw [hc E he, hcard])
    have hfilter : L.filter (fun G => decide (F ⊆ G)) = L.filter (fun G => decide (G = F)) := by
      apply List.filter_congr
      intro G hG
      have hh : F ⊆ G ↔ G = F := by
        constructor
        · intro hh
          exact (Finset.eq_of_subset_of_card_le hh (by rw [hc G hG, hcard])).symm
        · intro hh
          subst G
          exact fun _ h => h
      simp [hh]
    rw [hfilter, List.filter_eq]
    have hm : F ∈ L := hFE.symm ▸ he
    simp [hn.count, hm]

private theorem grid_face_count (A B : List (Finset Nat)) (VA VB : List Nat)
    (ha : A.Nodup) (hb : B.Nodup)
    (hca : ∀ E ∈ A, E.card = 2) (hcb : ∀ F ∈ B, F.card = 2)
    (hda : ∀ z, degree A z = if z ∈ VA then 2 else 0)
    (hdb : ∀ z, degree B z = if z ∈ VB then 2 else 0)
    (hsep : ∀ z ∈ VA, z ∉ VB)
    (S : Finset Nat) (hS : S.card = 3)
    (T : Finset Nat) (hT : T ∈ grid A B) (hST : S ⊆ T) :
    ((grid A B).filter (fun U => decide (S ⊆ U))).length = 2 := by
  let SA := S.filter (fun z => z ∈ VA)
  let SB := S.filter (fun z => z ∉ VA)
  have hsplit : ∀ E ∈ A, ∀ F ∈ B,
      (S ⊆ E ∪ F ↔ SA ⊆ E ∧ SB ⊆ F) := by
    intro E hE F hF
    constructor
    · intro h
      constructor
      · intro z hz
        obtain ⟨hzS,hzA⟩ := Finset.mem_filter.mp hz
        rcases Finset.mem_union.mp (h hzS) with he | hf
        · exact he
        · exact (hsep z hzA (mem_vertices_of_mem_edge hdb hF hf)).elim
      · intro z hz
        obtain ⟨hzS,hzA⟩ := Finset.mem_filter.mp hz
        rcases Finset.mem_union.mp (h hzS) with he | hf
        · exact (hzA (mem_vertices_of_mem_edge hda hE he)).elim
        · exact hf
    · intro h z hz
      by_cases hza : z ∈ VA
      · exact Finset.mem_union.mpr (Or.inl (h.1 (Finset.mem_filter.mpr ⟨hz,hza⟩)))
      · exact Finset.mem_union.mpr (Or.inr (h.2 (Finset.mem_filter.mpr ⟨hz,hza⟩)))
  obtain ⟨E,hE,F,hF,rfl⟩ := grid_mem.mp hT
  obtain ⟨hsA,hsB⟩ := (hsplit E hE F hF).mp hST
  have hsum : SA.card + SB.card = 3 := by
    simpa [SA, SB, hS] using (Finset.card_filter_add_card_filter_not (s := S) (fun z => z ∈ VA))
  have hleA : SA.card ≤ 2 := by simpa only [hca E hE] using Finset.card_le_card hsA
  have hleB : SB.card ≤ 2 := by simpa only [hcb F hF] using Finset.card_le_card hsB
  have hcount := grid_filter_length A B (fun E => decide (SA ⊆ E)) (fun F => decide (SB ⊆ F))
    (fun U => decide (S ⊆ U)) (by
      intro E hE F hF
      by_cases h1 : SA ⊆ E <;>
        by_cases h2 : SB ⊆ F <;>
        simp [hsplit E hE F hF, h1, h2])
  rw [hcount]
  have hcA := edge_contains_count A VA ha hca hda SA E hE hsA
  have hcB := edge_contains_count B VB hb hcb hdb SB F hF hsB
  by_cases h1 : SA.card = 1
  · rw [hcA.1 h1, hcB.2 (by omega)]
  · rw [hcA.2 (by omega), hcB.1 (by omega)]

/-- Exact parametric closed-core validity of the previously verified literal representation. -/
theorem cycleJoin_closedCore (r s : Nat) : ClosedTriangulationCore (cycleJoin r s) := by
  have hA := ae_valid r
  have hB := be_valid s
  have hp := support_perm r s
  have hsep : ∀ z ∈ aVertices r, z ∉ bVertices s := fun z ha hb => vertices_disjoint r s z ha hb
  have hdis : ∀ E ∈ ae r, ∀ F ∈ be s, ∀ z ∈ E, z ∉ F := by
    intro E hE F hF z hz hzF
    exact hsep z (mem_vertices_of_mem_edge hA.2.2 hE hz) (mem_vertices_of_mem_edge hB.2.2 hF hzF)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hmem : supportSet t ∈ grid (ae r) (be s) := hp.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩)
    obtain ⟨E,hE,F,hF,heq⟩ := grid_mem.mp hmem
    have hdf : Disjoint E F := Finset.disjoint_left.mpr (fun {z} hz => hdis E hE F hF z hz)
    have hc : (supportSet t).card = 4 := by
      rw [heq, Finset.card_union_of_disjoint hdf, hA.2.1 E hE, hB.2.1 F hF]
    change (↑t.verts : Multiset Nat).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change (supportSet t).card = t.verts.length
    rw [hc]
    rfl
  · have hn := hp.symm.nodup (grid_nodup (ae r) (be s) hA.1 hB.1 hdis)
    change List.Pairwise (· ≠ ·) ((cycleJoin r s).tets.map supportSet) at hn
    rw [List.pairwise_map] at hn
    exact hn.imp (by
      intro t u hne hs
      apply hne
      ext z
      simpa [supportSet] using hs z)
  · intro a b c habc hrep
    obtain ⟨t,ht,ha,hb,hc⟩ := hrep
    let S : Finset Nat := {a,b,c}
    have hS : S.card = 3 := by
      have hab : a ≠ b := fun h => (List.nodup_cons.mp habc).1 (by simp [h])
      have hac : a ≠ c := fun h => (List.nodup_cons.mp habc).1 (by simp [h])
      have hbc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp habc).2).1 (by simp [h])
      simp [S, hab, hac, hbc]
    have hT : supportSet t ∈ grid (ae r) (be s) := hp.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have hST : S ⊆ supportSet t := by
      intro z hz
      simp [S] at hz
      rcases hz with rfl | rfl | rfl <;> simp [supportSet, *]
    have hlen := grid_face_count (ae r) (be s) (aVertices r) (bVertices s)
      hA.1 hB.1 hA.2.1 hB.2.1 hA.2.2 hB.2.2 hsep S hS (supportSet t) hT hST
    have hfilter := (hp.filter (fun T => decide (S ⊆ T))).length_eq
    rw [List.filter_map, List.length_map] at hfilter
    have hpred : ∀ u : Tet, (S ⊆ supportSet u) ↔
        a ∈ u.verts ∧ b ∈ u.verts ∧ c ∈ u.verts := by
      intro u
      simp [S, supportSet, Finset.insert_subset_iff]
    have hcount :
        ((cycleJoin r s).tets.filter
          (fun u : Tet => decide (S ⊆ supportSet u))).length = 2 :=
      hfilter.trans hlen
    simpa only [hpred] using hcount

/-- Unconditional three-move family-level strict descent, with exact defect drop. -/
theorem cycleJoin_escape_unconditional (r s : Nat) :
    ∃ L : Triangulation, ClosedTriangulationCore L ∧
      Nonempty (triangulationTopologicalGeometricCarrier (cycleJoin r s) ≃ₜ
        triangulationTopologicalGeometricCarrier L) ∧
      PhiSupport L + 4 = PhiSupport (cycleJoin r s) :=
  cycleJoin_escape r s (cycleJoin_closedCore r s)

#print axioms cycleJoin_closedCore
#print axioms cycleJoin_escape_unconditional

end CycleJoinEscapeCandidate
end Poincare
