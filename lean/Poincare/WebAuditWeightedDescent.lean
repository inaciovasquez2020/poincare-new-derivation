import Poincare.PhiSupportEulerCount
import Mathlib.Tactic

namespace Poincare.WebAudit20261217

/-- The published seven cyclic generators of U(16), with the length-eight
    orbit represented only once per tetrahedron. Tetrahedron order does not
    enter incidence counts. -/
def shiftTet (t : Tet) (k : Nat) : Tet :=
  ⟨(t.v0+k)%16, (t.v1+k)%16, (t.v2+k)%16, (t.v3+k)%16⟩

def orbit (t : Tet) (len : Nat) : List Tet :=
  (List.range len).map (shiftTet t)

def u16 : Triangulation :=
  ⟨orbit ⟨0,1,4,6⟩ 16 ++ orbit ⟨0,1,4,9⟩ 16 ++
   orbit ⟨0,1,6,14⟩ 16 ++ orbit ⟨0,1,8,9⟩ 8 ++
   orbit ⟨0,1,8,10⟩ 16 ++ orbit ⟨0,1,10,14⟩ 16 ++
   orbit ⟨0,2,9,13⟩ 16⟩

def edgeDegree (u v : Nat) : Nat :=
  (u16.tets.filter (fun t => t.verts.contains u && t.verts.contains v)).length

def hasTriangle (u v w : Nat) : Bool :=
  u16.tets.any (fun t => t.verts.contains u && t.verts.contains v &&
    t.verts.contains w)

def blockers (u v : Nat) : List Nat :=
  (List.range 16).filter (fun w =>
    decide (w ≠ u ∧ w ≠ v ∧ hasTriangle u v w = false))

def repairCosts (u v : Nat) : List Nat :=
  (blockers u v).map (fun w => min (edgeDegree u w) (edgeDegree v w) - 1)

theorem u16_tetrahedron_count : u16.tets.length = 104 := by
  decide

/-- Exhaustive kernel-checked finite incidence statement. This is not a
    topological recognition theorem, and uses kernel reduction only. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem u16_edge_profile (u v : Fin 16) (hne : u ≠ v) :
    4 ≤ edgeDegree u.val v.val ∧
    edgeDegree u.val v.val ≤ 8 ∧
    (blockers u.val v.val).length = 14 - edgeDegree u.val v.val := by
  fin_cases u <;> fin_cases v <;> first | contradiction | decide

private theorem three_mul_length_le_sum (xs : List Nat)
    (h : ∀ x ∈ xs, 3 ≤ x) : 3 * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : 3 ≤ x := h x (by simp)
    have ht : ∀ y ∈ xs, 3 ≤ y := by
      intro y hy
      exact h y (by simp [hy])
    have hs := ih ht
    simp only [List.length_cons, List.sum_cons]
    omega

/-- For every distinct pair in the represented U(16), the proposed
    individual repair cost exceeds the contraction budget by at least 44
    in defect units. This is the weighted inequality, not a theorem
    asserting the legality or completeness of any move sequence. -/
theorem u16_weighted_repair_obstruction (u v : Fin 16) (hne : u ≠ v) :
    4 * (edgeDegree u.val v.val - 1) + 44 ≤
      4 * (repairCosts u.val v.val).sum := by
  obtain ⟨hdlo, hdhi, hcount⟩ := u16_edge_profile u v hne
  have hlen : (repairCosts u.val v.val).length =
      14 - edgeDegree u.val v.val := by
    simpa [repairCosts] using hcount
  have hmin : ∀ x ∈ repairCosts u.val v.val, 3 ≤ x := by
    intro x hx
    unfold repairCosts at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    unfold blockers at hw
    have hmem := List.mem_filter.mp hw
    have hwlt : w < 16 := List.mem_range.mp hmem.1
    have hp : w ≠ u.val ∧ w ≠ v.val ∧
        hasTriangle u.val v.val w = false :=
      of_decide_eq_true hmem.2
    let z : Fin 16 := ⟨w, hwlt⟩
    have huz : u ≠ z := by
      intro h
      exact hp.1 (congrArg Fin.val h).symm
    have hvz : v ≠ z := by
      intro h
      exact hp.2.1 (congrArg Fin.val h).symm
    have hu : 4 ≤ edgeDegree u.val w := (u16_edge_profile u z huz).1
    have hv : 4 ≤ edgeDegree v.val w := (u16_edge_profile v z hvz).1
    have hm : 4 ≤ min (edgeDegree u.val w) (edgeDegree v.val w) :=
      le_min hu hv
    omega
  have hs := three_mul_length_le_sum (repairCosts u.val v.val) hmin
  omega

/-- Transport the cone count to the actual repository defect, conditional
    on the two represented count identities and closed-core hypotheses.
    No ball, shelling, or interface existence is asserted here. -/
theorem represented_cone_profit_iff
    {K K' : Triangulation} (hK : ClosedTriangulationCore K)
    (hK' : ClosedTriangulationCore K') (b i e : Int)
    (ht : (K'.tets.length : Int) - (K.tets.length : Int) =
      (2*b-4) - (e-i+b-3))
    (hv : ((vertexSupport K').length : Int) -
      ((vertexSupport K).length : Int) = 1-i) :
    (PhiSupport K' : Int) - (PhiSupport K : Int) = 4*(b+2*i-2-e) ∧
      (PhiSupport K' < PhiSupport K ↔ b+2*i-2 < e) := by
  have h0 : (PhiSupport K : Int) + 4*((vertexSupport K).length : Int) =
      4*(K.tets.length : Int) := by
    exact_mod_cast hK.PhiSupport_add_four_mul_vertices_eq_four_mul_tets
  have h1 : (PhiSupport K' : Int) + 4*((vertexSupport K').length : Int) =
      4*(K'.tets.length : Int) := by
    exact_mod_cast hK'.PhiSupport_add_four_mul_vertices_eq_four_mul_tets
  constructor <;> omega

end Poincare.WebAudit20261217
