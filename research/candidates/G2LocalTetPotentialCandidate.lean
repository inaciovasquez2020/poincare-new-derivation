/-!
Append after the verified G2VertexLinkH1Candidate.lean in the same temporary
compilation. Parent: 83377d38bea2ce14a29a0c0f2f563860c8a190ab.
NOT_RUN. This proves local potential transport from actual link cycles;
the global face-cycle restriction and edge-star gluing remain separate.
-/
namespace Poincare
open scoped BigOperators

private theorem g2Pairwise_mem_of_symmetric {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ {a b}, r a b → r b a) {l : List α} (hp : l.Pairwise r)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : r a b := by
  induction hp with
  | nil => simp at ha
  | @cons c l hhead htail ih =>
      rcases List.mem_cons.mp ha with rfl | haTail
      · have hbTail : b ∈ l := by
          rcases List.mem_cons.mp hb with h | h
          · exact (hne h.symm).elim
          · exact h
        exact hhead b hbTail
      · rcases List.mem_cons.mp hb with rfl | hbTail
        · exact hsymm (hhead a haTail)
        · exact ih haTail hbTail

/-- The represented tetrahedra containing v inject into actual link triangles. -/
theorem g2_link_extraction_injective_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    {v : Nat} {τ ρ : Tet} (hτ : τ ∈ K.tets) (hρ : ρ ∈ K.tets)
    {σ : LinkTriangle} (hσ : τ.linkTriangleAt? v = some σ)
    (hρσ : ρ.linkTriangleAt? v = some σ) : τ = ρ := by
  by_contra hne
  have hn : ¬ SameTetVertices τ ρ :=
    g2Pairwise_mem_of_symmetric
      (r := fun a b : Tet => ¬ SameTetVertices a b)
      (fun h h' => h (fun y => (h' y).symm)) hcore.2.1 hτ hρ hne
  apply hn
  intro y
  by_cases hyv : y = v
  · subst y
    have hvτ : v ∈ τ.verts := by
      rw [← τ.linkTriangleAt?_isSome_iff v]
      simp [hσ]
    have hvρ : v ∈ ρ.verts := by
      rw [← ρ.linkTriangleAt?_isSome_iff v]
      simp [hρσ]
    exact ⟨fun _ => hvρ, fun _ => hvτ⟩
  · exact (τ.mem_linkTriangleAt?_iff v y σ hσ hyv).symm.trans
      (ρ.mem_linkTriangleAt?_iff v y σ hρσ hyv)

/-- For a genuine link 1-cycle, a potential on ambient tetrahedra realizes
its coefficient on every represented link edge at the two actual cofaces. -/
theorem g2_local_tet_potential_of_link_cycle_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    {v : Nat} (hv : v ∈ vertexSupport K)
    (s : VertexLinkMod2Edge K hcore v → ZMod 2)
    (hs : s ∈ LinearMap.ker (vertexLinkMod2BoundaryOne K hcore v)) :
    ∃ B : Tet → ZMod 2, ∀ (e : VertexLinkMod2Edge K hcore v) (τ ρ : Tet),
      τ ∈ K.tets → ρ ∈ K.tets → τ ≠ ρ →
      v ∈ τ.verts → e.1.lo ∈ τ.verts → e.1.hi ∈ τ.verts →
      v ∈ ρ.verts → e.1.lo ∈ ρ.verts → e.1.hi ∈ ρ.verts →
      B τ + B ρ = s e := by
  classical
  have hH1 := g2_vertex_link_mod2_h1_zero_candidate hcore hM hv
  have hs' : s ∈ LinearMap.range (vertexLinkMod2BoundaryTwo K hcore v) := by
    rw [← (vertexLinkMod2H1Zero_iff K hcore v).1 hH1]
    exact hs
  obtain ⟨b, hb⟩ := hs'
  let T := VertexLinkMod2Triangle K v
  let B (τ : Tet) : ZMod 2 :=
    match τ.linkTriangleAt? v with
    | none => 0
    | some σ => if hm : σ ∈ vertexLinkTriangles K v then
        b (⟨σ, List.mem_toFinset.mpr hm⟩ : T) else 0
  refine ⟨B, ?_⟩
  intro e τ ρ hτ hρ hne hvτ hloτ hhiτ hvρ hloρ hhiρ
  obtain ⟨σ, hσ, hτσ⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
  obtain ⟨η, hη, hρη⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v ρ hρ hvρ
  have hση : σ ≠ η := by
    intro heq
    subst η
    exact hne (g2_link_extraction_injective_candidate hcore hτ hρ hτσ hρη)
  have he : e.1 ∈ vertexLinkEdges K hcore v := List.mem_toFinset.mp e.2
  have hrep := (mem_vertexLinkEdges_iff K hcore v e.1).1 he
  have hcenter := e.1.RepresentedAt_center_ne K hcore v hrep
  have heσ : e.1.InTriangle σ :=
    (τ.linkTriangleAt?_edge_iff v σ e.1 hτσ hcenter.1.symm hcenter.2.symm).2
      ⟨hvτ, hloτ, hhiτ⟩
  have heη : e.1.InTriangle η :=
    (ρ.linkTriangleAt?_edge_iff v η e.1 hρη hcenter.1.symm hcenter.2.symm).2
      ⟨hvρ, hloρ, hhiρ⟩
  let se : T := ⟨σ, List.mem_toFinset.mpr hσ⟩
  let re : T := ⟨η, List.mem_toFinset.mpr hη⟩
  have hcard : (Finset.univ.filter (fun t : T => e.1.InTriangle t.1)).card = 2 := by
    let S := (vertexLinkTriangles K v).toFinset
    rw [Finset.card_filter, Finset.univ_eq_attach S]
    rw [Finset.sum_attach S (fun t => if e.1.InTriangle t then 1 else 0)]
    rw [← Finset.card_filter]
    change ((vertexLinkTriangles K v).toFinset.filter (fun t => e.1.InTriangle t)).card = 2
    have heq : (vertexLinkTriangles K v).toFinset.filter (fun t => e.1.InTriangle t) =
        ((vertexLinkTriangles K v).filter (fun t => decide (e.1.InTriangle t))).toFinset := by
      ext; simp
    rw [heq, List.toFinset_card_of_nodup]
    · exact represented_linkEdge_link_incidence_two K hcore v e.1 hrep
    · exact (vertexLinkTriangles_nodup K hcore v).filter _
  have hsr : se ≠ re := fun h => hση (congrArg (fun t : T => t.1) h)
  have hfilter : Finset.univ.filter (fun t : T => e.1.InTriangle t.1) = {se, re} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [se, re, heσ, heη]
    · rw [hcard]
      simp [hsr]
  have hval := congrFun hb e
  simp only [vertexLinkMod2BoundaryTwo, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, vertexLinkMod2BoundaryTwoMatrix] at hval
  change (∑ t : T, (if e.1.InTriangle t.1 then 1 else 0) * b t) = s e at hval
  simp_rw [ite_mul, one_mul, zero_mul] at hval
  rw [← Finset.sum_filter, hfilter] at hval
  have hsum : b se + b re = s e := by
    have hnot : se ∉ ({re} : Finset T) := by
      simpa only [Finset.mem_singleton] using hsr
    rw [Finset.sum_insert hnot, Finset.sum_singleton] at hval
    exact hval
  have hBτ : B τ = b se := by simp only [B, hτσ, dif_pos hσ, se]
  have hBρ : B ρ = b re := by simp only [B, hρη, dif_pos hη, re]
  rw [hBτ, hBρ, hsum]

#print axioms g2_link_extraction_injective_candidate
#print axioms g2_local_tet_potential_of_link_cycle_candidate
end Poincare
