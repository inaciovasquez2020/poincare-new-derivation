import Poincare.PhiSupportEulerCount
import Mathlib.Tactic

namespace Poincare

/-- Vertex sets of the represented lists, not a second potential. -/
def g3TetSupport (ts : List Tet) : Finset Nat :=
  (ts.flatMap Tet.verts).toFinset

def g3BoundarySupport (fs : List LinkTriangle) : Finset Nat :=
  (fs.flatMap LinkTriangle.verts).toFinset

def g3ConeTets (z : Nat) (fs : List LinkTriangle) : List Tet :=
  fs.map (fun f => ⟨z, f.v0, f.v1, f.v2⟩)

def g3InteriorVertices (region : List Tet)
    (boundary : List LinkTriangle) : Finset Nat :=
  g3TetSupport region \ g3BoundarySupport boundary

theorem g3_tetSupport_append (A B : List Tet) :
    g3TetSupport (A ++ B) = g3TetSupport A ∪ g3TetSupport B := by
  ext v
  simp only [g3TetSupport, List.mem_toFinset, List.mem_flatMap,
    Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨t, ht, hv⟩
    rcases ht with h | h
    · exact Or.inl ⟨t, h, hv⟩
    · exact Or.inr ⟨t, h, hv⟩
  · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
    · exact ⟨t, Or.inl ht, hv⟩
    · exact ⟨t, Or.inr ht, hv⟩

theorem g3_tetSupport_perm {A B : List Tet} (h : A.Perm B) :
    g3TetSupport A = g3TetSupport B := by
  ext v
  simp only [g3TetSupport, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hv⟩
    exact ⟨t, h.mem_iff.mp ht, hv⟩
  · rintro ⟨t, ht, hv⟩
    exact ⟨t, h.mem_iff.mpr ht, hv⟩

theorem g3_tetSupport_card (K : Triangulation) :
    (g3TetSupport K.tets).card = (vertexSupport K).length := by
  have hnodup : (vertexSupport K).Nodup := by
    unfold vertexSupport
    exact eraseDups_nodup_nat (allVerts K)
  have hset : (vertexSupport K).toFinset = g3TetSupport K.tets := by
    ext v
    simp only [g3TetSupport, List.mem_toFinset]
    exact mem_vertexSupport_iff K v
  rw [← hset, List.toFinset_card_of_nodup hnodup]

theorem g3_cone_support (z : Nat) (fs : List LinkTriangle)
    (hne : fs ≠ []) :
    g3TetSupport (g3ConeTets z fs) = insert z (g3BoundarySupport fs) := by
  ext v
  simp only [g3TetSupport, g3BoundarySupport, List.mem_toFinset,
    List.mem_flatMap, Finset.mem_insert]
  constructor
  · rintro ⟨t, ht, hv⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    change v ∈ z :: f.verts at hv
    rcases List.mem_cons.mp hv with h | h
    · exact Or.inl h
    · exact Or.inr ⟨f, hf, h⟩
  · rintro (rfl | ⟨f, hf, hv⟩)
    · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil fs hne
      exact ⟨⟨v, f.v0, f.v1, f.v2⟩,
        List.mem_map.mpr ⟨f, hf, rfl⟩, by simp [Tet.verts]⟩
    · refine ⟨⟨z, f.v0, f.v1, f.v2⟩,
        List.mem_map.mpr ⟨f, hf, rfl⟩, ?_⟩
      change v ∈ z :: f.verts
      exact List.mem_cons.mpr (Or.inr hv)

/-- The actual endpoint lists and the exact common-vertex interface imply
both count balances. The interface does not assert a ball, nor certify
homeomorphism; those are independent geometric hypotheses. -/
theorem g3_region_count_balance
    {K L : Triangulation}
    (exterior region : List Tet) (boundary : List LinkTriangle) (z : Nat)
    (hK : K.tets.Perm (exterior ++ region))
    (hL : L.tets.Perm (exterior ++ g3ConeTets z boundary))
    (hInterface : g3TetSupport exterior ∩ g3TetSupport region =
      g3BoundarySupport boundary)
    (hFresh : z ∉ g3TetSupport K.tets)
    (hBoundary : boundary ≠ []) :
    L.tets.length + region.length = K.tets.length + boundary.length ∧
    (vertexSupport L).length + (g3InteriorVertices region boundary).card =
      (vertexSupport K).length + 1 := by
  have hKS : g3TetSupport K.tets =
      g3TetSupport exterior ∪ g3TetSupport region :=
    (g3_tetSupport_perm hK).trans (g3_tetSupport_append _ _)
  have hLS : g3TetSupport L.tets =
      g3TetSupport exterior ∪ insert z (g3BoundarySupport boundary) := by
    rw [g3_tetSupport_perm hL, g3_tetSupport_append, g3_cone_support z boundary hBoundary]
  have hBsubE : g3BoundarySupport boundary ⊆ g3TetSupport exterior := by
    intro v hv
    rw [← hInterface] at hv
    exact (Finset.mem_inter.mp hv).1
  have hBsubR : g3BoundarySupport boundary ⊆ g3TetSupport region := by
    intro v hv
    rw [← hInterface] at hv
    exact (Finset.mem_inter.mp hv).2
  have hzE : z ∉ g3TetSupport exterior := by
    intro hz
    apply hFresh
    rw [hKS]
    exact Finset.mem_union.mpr (Or.inl hz)
  have hUnion : g3TetSupport exterior ∪ insert z (g3BoundarySupport boundary) =
      insert z (g3TetSupport exterior) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert]
    have hsub : v ∈ g3BoundarySupport boundary → v ∈ g3TetSupport exterior :=
      fun hv => hBsubE hv
    tauto
  have hKcard : (vertexSupport K).length + (g3BoundarySupport boundary).card =
      (g3TetSupport exterior).card + (g3TetSupport region).card := by
    rw [← g3_tetSupport_card K, hKS, ← hInterface]
    exact Finset.card_union_add_card_inter _ _
  have hIcard : (g3InteriorVertices region boundary).card +
      (g3BoundarySupport boundary).card = (g3TetSupport region).card :=
    Finset.card_sdiff_add_card_eq_card hBsubR
  have hLcard : (vertexSupport L).length = (g3TetSupport exterior).card + 1 := by
    rw [← g3_tetSupport_card L, hLS, hUnion, Finset.card_insert_of_notMem hzE]
  have hKt := hK.length_eq
  have hLt := hL.length_eq
  simp only [List.length_append, g3ConeTets, List.length_map] at hKt hLt
  constructor <;> omega

/-- Signed change derived directly from the represented lists and their
interface, without assuming the endpoint count equations. -/
theorem g3_represented_cone_delta
    {K L : Triangulation}
    (hcoreK : ClosedTriangulationCore K) (hcoreL : ClosedTriangulationCore L)
    (exterior region : List Tet) (boundary : List LinkTriangle) (z : Nat)
    (hK : K.tets.Perm (exterior ++ region))
    (hL : L.tets.Perm (exterior ++ g3ConeTets z boundary))
    (hInterface : g3TetSupport exterior ∩ g3TetSupport region =
      g3BoundarySupport boundary)
    (hFresh : z ∉ g3TetSupport K.tets)
    (hBoundary : boundary ≠ []) :
    (PhiSupport L : ℤ) - (PhiSupport K : ℤ) =
      4 * ((boundary.length : ℤ) - (region.length : ℤ) +
        ((g3InteriorVertices region boundary).card : ℤ) - 1) := by
  obtain ⟨ht, hv⟩ := g3_region_count_balance exterior region boundary z
    hK hL hInterface hFresh hBoundary
  have hPK := hcoreK.PhiSupport_add_four_mul_vertices_eq_four_mul_tets
  have hPL := hcoreL.PhiSupport_add_four_mul_vertices_eq_four_mul_tets
  omega

/-- Exact endpoint profitability in represented face/tetrahedron counts.
Closed-core endpoints are required, but topology preservation is not
inferred merely from the vertex interface. -/
theorem g3_represented_cone_profit_iff
    {K L : Triangulation}
    (hcoreK : ClosedTriangulationCore K) (hcoreL : ClosedTriangulationCore L)
    (exterior region : List Tet) (boundary : List LinkTriangle) (z : Nat)
    (hK : K.tets.Perm (exterior ++ region))
    (hL : L.tets.Perm (exterior ++ g3ConeTets z boundary))
    (hInterface : g3TetSupport exterior ∩ g3TetSupport region =
      g3BoundarySupport boundary)
    (hFresh : z ∉ g3TetSupport K.tets)
    (hBoundary : boundary ≠ []) :
    PhiSupport L < PhiSupport K ↔
      boundary.length + (g3InteriorVertices region boundary).card ≤ region.length := by
  have h := g3_represented_cone_delta hcoreK hcoreL exterior region boundary z
    hK hL hInterface hFresh hBoundary
  omega

end Poincare

#print axioms Poincare.g3_tetSupport_append
#print axioms Poincare.g3_tetSupport_perm
#print axioms Poincare.g3_tetSupport_card
#print axioms Poincare.g3_cone_support
#print axioms Poincare.g3_region_count_balance
#print axioms Poincare.g3_represented_cone_delta
#print axioms Poincare.g3_represented_cone_profit_iff
