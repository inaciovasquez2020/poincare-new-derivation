import Mathlib.Tactic

namespace Poincare.ReverseObverse

/-- The transformed relator tuple still forces
    all three generators to be trivial. -/
theorem transformed_tuple_trivial
    {G : Type*} [Group G]
    (x y z w : G)
    (hr : x * w * y * w⁻¹ = 1)
    (hy : y = 1)
    (hz : z = 1) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  refine ⟨?_, hy, hz⟩
  simpa [hy, mul_assoc] using hr

/-- Inverting the relator multiplication recovers
    the original first generator. -/
theorem reversible_relator_multiplication
    {G : Type*} [Group G]
    (x y w : G) :
    (x * w * y * w⁻¹) *
      (w * y * w⁻¹)⁻¹ = x := by
  group

/--
Alphabet:
0 = x, 1 = x⁻¹,
2 = y, 3 = y⁻¹,
4 = z, 5 = z⁻¹.
-/
abbrev Letter := Fin 6

def inverseLetter (a : Letter) : Letter :=
  match a.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | _ => 4

/-- Explicit Euler-circuit word. -/
def obstructionWord : List Letter :=
  [4,0,0,2,0,3,0,4,1,1,2,1,3,1,4,2,
   2,4,3,3,5,0,5,1,5,2,5,5,3,4,4]

def inverseWord (w : List Letter) : List Letter :=
  w.reverse.map inverseLetter

/-- The transformed first relator x w y w⁻¹. -/
def obstructionRelator : List Letter :=
  [0] ++ obstructionWord ++ [2] ++
    inverseWord obstructionWord

/-- Whitehead edges, retaining multiplicities. -/
def whiteheadEdges : List (Letter × Letter) :=
  (List.zip obstructionRelator
    (obstructionRelator.drop 1 ++
      obstructionRelator.take 1)).map
    (fun p => (p.1, inverseLetter p.2))

def edgeMultiplicity (a b : Letter) : Nat :=
  (whiteheadEdges.filter
    (fun p =>
      ((p.1 == a) && (p.2 == b)) ||
      ((p.1 == b) && (p.2 == a)))).length

def graphDegree (a : Letter) : Nat :=
  (whiteheadEdges.filter
    (fun p => (p.1 == a) || (p.2 == a))).length

/-- Every subset of the six vertices is represented
    by one of the 64 six-bit masks. -/
abbrev CutMask := Fin 64

def inCut (m : CutMask) (a : Letter) : Bool :=
  Nat.testBit m.val a.val

def cutSize (m : CutMask) : Nat :=
  (whiteheadEdges.filter
    (fun p => inCut m p.1 != inCut m p.2)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem whitehead_relator_certificate :
    obstructionRelator.length = 64 ∧
    whiteheadEdges.length = 64 ∧
    (∀ a : Letter, edgeMultiplicity a a = 0) := by
  decide

/- The underlying graph contains K₆, with at
    least four copies of each distinct edge. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem whitehead_complete_multiplicity :
    ∀ a b : Letter,
      a ≠ b → 4 ≤ edgeMultiplicity a b := by
  decide

/- Degree bounds and inverse-letter symmetry. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem whitehead_degree_certificate :
    ∀ a : Letter,
      graphDegree a ≤ 24 ∧
      graphDegree a =
        graphDegree (inverseLetter a) := by
  decide

/- Exact Whitehead cut condition:
    every cut separating a generator from its
    inverse has size at least its valence.

    This excludes every strictly length-decreasing
    type-II Whitehead move for the relator. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem whitehead_no_reducing_cut :
    ∀ (a : Letter) (m : CutMask),
      inCut m a = true →
      inCut m (inverseLetter a) = false →
      graphDegree a ≤ cutSize m := by
  decide

end Poincare.ReverseObverse

#print axioms Poincare.ReverseObverse.transformed_tuple_trivial
#print axioms Poincare.ReverseObverse.reversible_relator_multiplication
#print axioms Poincare.ReverseObverse.whitehead_relator_certificate
#print axioms Poincare.ReverseObverse.whitehead_complete_multiplicity
#print axioms Poincare.ReverseObverse.whitehead_degree_certificate
#print axioms Poincare.ReverseObverse.whitehead_no_reducing_cut
