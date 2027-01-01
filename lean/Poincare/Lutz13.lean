import Std

/- Finite Pachner replay for Lutz S(13,56), arXiv:math/0309149,
   Table 2 together with the eighteen facets containing vertex 13.
   Vertex j has bit j-1. Move (a,b) removes a * boundary(b)
   and inserts boundary(a) * b. The ambient PL interpretation and
   identification with the published triangulation are external. -/
namespace Lutz13

def facets : List Nat := [78,90,108,120,149,291,353,368,526,538,556,568,582,657,658,705,706,1045,1157,1217,1218,1300,1314,1328,1410,1412,1553,1584,2083,2145,2148,2307,2434,2436,2625,2628,2817,2820,4178,4242,4244,4372,4417,4432,4644,4865,4868,5154,5185,5186,5633,5664,6178,6180,6274,6276]
def moves : List (Nat × Nat) := [(291,8192),(35,10240),(3,10496),(289,8256),(33,10304),(321,12288),(2113,8704),(2049,8960),(257,12800),(577,8320),(193,9216),(65,13312),(4097,9728),(2144,8196),(2112,8708),(2560,8452),(768,12292),(100,8200),(4356,8208),(4352,8272),(320,8240),(96,8216)]

def bits (x : Nat) : List Nat :=
  ((List.range 14).map (fun i => 2^i)).filter (fun j => x &&& j != 0)

def side (a b : Nat) : List Nat := (bits b).map (fun j => a + (b-j))

def replay (ts : List Nat) : List (Nat × Nat) → Bool
  | [] => ts.length == 56 && ts.foldl (fun s t => s ||| t) 0 == 16383
  | (a,b)::ms =>
    let old := side a b
    let hit := ts.filter (fun t => t &&& a == a)
    a != 0 && b != 0 && a + b < 16384 && (a &&& b) == 0 &&
    (bits (a+b)).length == 5 &&
    !(ts.any (fun t => t &&& b == b)) &&
    hit.length == old.length && old.all (fun t => hit.contains t) &&
    replay (side b a ++ ts.filter (fun t => t &&& a != a)) ms

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
theorem input_check : facets.length = 56 ∧ facets.Pairwise (· ≠ ·) ∧
    facets.all (fun t => t < 8192 && (bits t).length == 4) = true ∧
    moves.length = 22 := by decide +kernel

theorem replay_check : replay facets moves = true := by decide +kernel

/-- Intersection with earlier facets consists exactly of the specified
    boundary triangles and their subfaces. Each occurs once. -/
def shell (prior : List Nat) : List (Nat × Nat) → Bool
  | [] => prior.length == 22
  | (a,b)::ms =>
    let r := b - 8192
    let t := a + r
    b >= 8192 && facets.contains t &&
    (if prior.isEmpty then r == 0 else r != 0 && (bits r).length <= 3) &&
    !(prior.any (fun s => s &&& r == r)) &&
    (side a r).all (fun f => (prior.filter (fun s => s &&& f == f)).length == 1) &&
    shell (t :: prior) ms

def levels (ts : List Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (a,b)::ms =>
    let next := side b a ++ ts.filter (fun t => t &&& a != a)
    let v := (bits (next.foldl (fun s t => s ||| t) 0)).length
    (4 * (next.length - v)) :: levels next ms

theorem shell_check : shell [] moves = true := by decide +kernel
theorem phi_check : levels facets moves =
    [180,184,180,184,180,184,188,184,180,184,188,184,180,184,180,176,172,176,180,176,172,168] := by
  decide +kernel

#print axioms input_check
#print axioms replay_check
#print axioms shell_check
#print axioms phi_check
end Lutz13

