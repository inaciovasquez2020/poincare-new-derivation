import Poincare.Move23GeometricCarrierHomeomorph
import Poincare.Move32GeometricCarrierHomeomorph
import Poincare.Move41GeometricCarrierHomeomorph

namespace ResidualTripleMoves

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

inductive Anchor where
  | a | b | c | d
  deriving DecidableEq

def idx : Anchor → Nat
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3

abbrev Residual := Nat → Nat → Bool
abbrev Ports := List (Nat × Bool)
abbrev Edges := List (Nat × Nat)

def bit (b : Bool) : Nat :=
  if b then 1 else 0

def edge4
    (ab ac ad bc bd cd : Bool)
    (i j : Nat) : Bool :=
  match (min i j, max i j) with
  | (0, 1) => ab
  | (0, 2) => ac
  | (0, 3) => ad
  | (1, 2) => bc
  | (1, 3) => bd
  | (2, 3) => cd
  | _ => false

def triple
    (r : Residual) (i j k : Nat) : Bool :=
  r i j && r i k && r j k

def validFace
    (r : Residual) (i j k : Nat) : Bool :=
  !((bit (r i j) +
     bit (r i k) +
     bit (r j k)) == 1)

def validTet (r : Residual) : Bool :=
  validFace r 0 1 2 &&
  validFace r 0 1 3 &&
  validFace r 0 2 3 &&
  validFace r 1 2 3

def edgeIf
    (b : Bool) (u v : Nat) : Edges :=
  if b then [(u, v)] else []

def activeVertices
    (n : Nat) (ps : Ports)
    (es : Edges) : List Nat :=
  (List.range n).filter (fun v =>
    ps.any (fun p =>
      (p.1 == v) && p.2) ||
    es.any (fun p =>
      (p.1 == v) || (p.2 == v)))

def reachable
    (es : Edges) : Nat → Nat → Nat → Bool
  | 0, a, b => a == b
  | k + 1, a, b =>
      (a == b) ||
      es.any (fun p =>
        ((a == p.1) &&
          reachable es k p.2 b) ||
        ((a == p.2) &&
          reachable es k p.1 b))

-- Checks connected active local graph and its cycle rank.
-- An empty active graph has rank zero.

def graphOK
    (n : Nat) (ps : Ports)
    (es : Edges) (debt : Nat) : Bool :=
  let vs := activeVertices n ps es
  if vs.isEmpty then
    debt == 0
  else
    vs.all (fun a =>
      vs.all (fun b =>
        reachable es n a b)) &&
    (es.length + 1 == vs.length + debt)

-- Anchored 1 -> 4 insertion.
-- Vertex 4 inherits the anchor's local equivalence class.

def anchored
    (r : Residual) (a : Anchor) : Residual :=
  fun i j =>
    if i == 4 then
      if j == 4 then false else r (idx a) j
    else if j == 4 then
      r i (idx a)
    else r i j

def ports4 (r : Residual) : Ports :=
  [(0, triple r 1 2 3),
   (1, triple r 0 2 3),
   (2, triple r 0 1 3),
   (3, triple r 0 1 2)]

def edges4 (r : Residual) : Edges :=
  edgeIf (triple r 4 2 3) 0 1 ++
  edgeIf (triple r 4 1 3) 0 2 ++
  edgeIf (triple r 4 1 2) 0 3 ++
  edgeIf (triple r 4 0 3) 1 2 ++
  edgeIf (triple r 4 0 2) 1 3 ++
  edgeIf (triple r 4 0 1) 2 3

theorem anchored_local_neutral
    (ab ac ad bc bd cd : Bool)
    (a : Anchor) :
    let r := edge4 ab ac ad bc bd cd
    let q := anchored r a
    let ps := ports4 r
    validTet r = true →
      (graphOK 1
          (ps.map (fun p => (0, p.2)))
          [] 0 &&
       graphOK 4 ps (edges4 q) 0 &&
       (ps.any (fun p => p.2) ||
         (edges4 q).isEmpty)) = true := by
  cases ab <;> cases ac <;> cases ad <;>
    cases bc <;> cases bd <;> cases cd <;>
    cases a <;> decide

-- Triple-face 2 -> 3 model.
-- Equatorial vertices 0, 1, 2 are in distinct classes.
-- Anchor d denotes an unanchored opposite vertex.

def color
    (d e : Anchor) (i : Nat) : Nat :=
  if i == 3 then idx d
  else if i == 4 then
    if idx e == 3 then 4 else idx e
  else i

def bipyramid
    (d e : Anchor) : Residual :=
  fun i j => !(color d e i == color d e j)

def portsTwo (r : Residual) : Ports :=
  [(0, triple r 0 1 3),
   (0, triple r 0 2 3),
   (0, triple r 1 2 3),
   (1, triple r 0 1 4),
   (1, triple r 0 2 4),
   (1, triple r 1 2 4)]

def portsThree (r : Residual) : Ports :=
  [(0, triple r 0 1 3),
   (1, triple r 0 2 3),
   (2, triple r 1 2 3),
   (0, triple r 0 1 4),
   (1, triple r 0 2 4),
   (2, triple r 1 2 4)]

def edgesTwo (r : Residual) : Edges :=
  edgeIf (triple r 0 1 2) 0 1

def edgesThree (r : Residual) : Edges :=
  edgeIf (triple r 0 3 4) 0 1 ++
  edgeIf (triple r 1 3 4) 0 2 ++
  edgeIf (triple r 2 3 4) 1 2

def insertionDebt (d e : Anchor) : Nat :=
  if idx d == 3 && idx e == 3
  then 1 else 0

theorem triple_face_exact_debt
    (d e : Anchor) :
    let r := bipyramid d e
    (graphOK 2
        (portsTwo r) (edgesTwo r) 0 &&
     graphOK 3
        (portsThree r) (edgesThree r)
        (insertionDebt d e) &&
     (portsTwo r).any (fun p => p.2)) = true := by
  cases d <;> cases e <;> decide

-- Fully residual edge removal, allowing every
-- equatorial residual pattern in the local graph model.

def fullSpokes
    (ab ac bc : Bool) : Residual :=
  fun i j =>
    if i == j then false
    else if i ≤ 2 ∧ j ≤ 2 then
      edge4 ab ac false bc false false i j
    else true

theorem fully_residual_removal
    (ab ac bc : Bool) :
    let r := fullSpokes ab ac bc
    graphOK 3
      (portsThree r) (edgesThree r) 1 = true ∧
    (edgesTwo r).length ≤ 1 := by
  cases ab <;> cases ac <;> cases bc <;>
    decide

end ResidualTripleMoves

namespace Poincare

-- Actual inverse of the existing native 4 -> 1 theorem.
-- This requires a certified legal inverse configuration.

theorem tripleDual_inverse41_carrier
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move41Site)
    (hlegal : s.LegalIn K) :
    Nonempty (
      triangulationTopologicalGeometricCarrier (s.replace K)
      ≃ₜ
      triangulationTopologicalGeometricCarrier K) :=
  ⟨(hcore.move41GeometricCarrierHomeomorph s hlegal).symm⟩

end Poincare

#print axioms ResidualTripleMoves.anchored_local_neutral
#print axioms ResidualTripleMoves.triple_face_exact_debt
#print axioms ResidualTripleMoves.fully_residual_removal
#print axioms Poincare.tripleDual_inverse41_carrier
#print axioms Poincare.ClosedTriangulationCore.move23GeometricCarrierHomeomorph
#print axioms Poincare.ClosedTriangulationCore.move32GeometricCarrierHomeomorph
#print axioms Poincare.ClosedTriangulationCore.move41GeometricCarrierHomeomorph
