import Poincare.TripleDualNativeMoves
import Poincare.Move23ClosedCorePreservation
import Poincare.Move32ClosedCorePreservation

namespace JunctionAccounting
open ResidualTripleMoves
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

def full (r : Residual) (a b c d : Nat) : Nat :=
  bit (r a b && r a c && r a d && r b c && r b d && r c d)

def good (r : Residual) (a b c d : Nat) : Bool :=
  validFace r a b c && validFace r a b d &&
    validFace r a c d && validFace r b c d

def rr (ab ac bc ad bd cd ae be ce de : Bool) (i j : Nat) : Bool :=
  match (min i j, max i j) with
  | (0,1) => ab | (0,2) => ac | (1,2) => bc
  | (0,3) => ad | (1,3) => bd | (2,3) => cd
  | (0,4) => ae | (1,4) => be | (2,4) => ce
  | (3,4) => de | _ => false

def diag (ad bd cd ae be ce : Bool) : Bool :=
  (ad || ae) && (bd || be) && (cd || ce)

def w3 (ab ac bc : Bool) : Nat := bit ab + bit ac + bit bc

def allSpokes (ad bd cd ae be ce : Bool) : Bool :=
  ad && bd && cd && ae && be && ce

def oldOK (r : Residual) : Bool := good r 0 1 2 3 && good r 0 1 2 4

def newOK (r : Residual) : Bool :=
  good r 0 1 3 4 && good r 0 2 3 4 && good r 1 2 3 4

def oldN4 (r : Residual) : Nat := full r 0 1 2 3 + full r 0 1 2 4

def newN4 (r : Residual) : Nat :=
  full r 0 1 3 4 + full r 0 2 3 4 + full r 1 2 3 4

theorem anchored_n4
    (ab ac ad bc bd cd : Bool) (anchor : Anchor) :
    let r := edge4 ab ac ad bc bd cd
    let q := anchored r anchor
    validTet r = true →
      full q 0 1 2 4 + full q 0 1 3 4 +
      full q 0 2 3 4 + full q 1 2 3 4 = full r 0 1 2 3 := by
  cases ab <;> cases ac <;> cases ad <;> cases bc <;>
    cases bd <;> cases cd <;> cases anchor <;> decide

theorem nonzero_face_23
    (ab ac bc ad bd cd ae be ce : Bool) :
    let r := rr ab ac bc ad bd cd ae be ce (diag ad bd cd ae be ce)
    let w := w3 ab ac bc
    oldOK r = true → w ≠ 0 →
      newOK r = true ∧ newN4 r = oldN4 r +
        (if allSpokes ad bd cd ae be ce then 4 - w else 0) := by
  cases ab <;> cases ac <;> cases bc <;> cases ad <;>
    cases bd <;> cases cd <;> cases ae <;> cases be <;> cases ce <;> decide

theorem residual_edge_32
    (ab ac bc ad bd cd ae be ce : Bool) :
    let r := rr ab ac bc ad bd cd ae be ce true
    newOK r = true →
      oldN4 r ≤ newN4 r ∧
      (allSpokes ad bd cd ae be ce = false →
        oldN4 r = newN4 r ∧ w3 ab ac bc ≠ 1) := by
  cases ab <;> cases ac <;> cases bc <;> cases ad <;>
    cases bd <;> cases cd <;> cases ae <;> cases be <;> cases ce <;> decide

theorem fully_residual_32 (ab ac bc : Bool) :
    let r := rr ab ac bc true true true true true true true
    newN4 r = w3 ab ac bc ∧
    oldN4 r = (if w3 ab ac bc = 3 then 2 else 0) := by
  cases ab <;> cases ac <;> cases bc <;> decide

end JunctionAccounting

namespace Poincare

-- Native carrier for the chord-bypass sequence: inverse 41, then two 23 moves.
-- Legality and the inverse configuration are supplied, not inferred by this theorem.
theorem junction_chord_bypass_carrier
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (ins : Move41Site) (hi : ins.LegalIn K)
    (s : Move23Site) (hs : s.LegalIn K)
    (t : Move23Site) (ht : t.LegalIn (s.replace K)) :
    ClosedTriangulationCore (t.replace (s.replace K)) ∧
    Nonempty (triangulationTopologicalGeometricCarrier (ins.replace K) ≃ₜ
      triangulationTopologicalGeometricCarrier (t.replace (s.replace K))) := by
  have hmid := hcore.move23Site_replace_closedCore s hs
  refine ⟨hmid.move23Site_replace_closedCore t ht, ?_⟩
  exact ⟨((hcore.move41GeometricCarrierHomeomorph ins hi).symm.trans
    (hcore.move23GeometricCarrierHomeomorph s hs)).trans
    (hmid.move23GeometricCarrierHomeomorph t ht)⟩

end Poincare

#print axioms JunctionAccounting.anchored_n4
#print axioms JunctionAccounting.nonzero_face_23
#print axioms JunctionAccounting.residual_edge_32
#print axioms JunctionAccounting.fully_residual_32
#print axioms Poincare.junction_chord_bypass_carrier
