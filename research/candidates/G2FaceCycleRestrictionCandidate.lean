/-!
Actual ambient face 2-chains and restriction to a represented vertex link.
Append after G2LocalTetPotentialCandidate.lean in the existing CI compilation.
Parent: 76f55cf1878d0286efd2968d99f81c87a847dac7. Lean NOT_RUN.
The face supports are unordered, deduplicated three-element subsets of actual
 tetrahedra. The cycle condition is the usual mod-two edge incidence equation.
-/
namespace Poincare
open scoped BigOperators

/-- Exactly the represented three-vertex supports, each counted once. -/
noncomputable def g2ActualFaces (K : Triangulation) : Finset (Finset Nat) := by
  letI : DecidableEq Tet := Classical.decEq Tet
  exact K.tets.toFinset.biUnion (fun t => t.verts.toFinset.powersetCard 3)

theorem g2_mem_actualFaces_iff (K : Triangulation) (f : Finset Nat) :
    f ∈ g2ActualFaces K ↔ f.card = 3 ∧
      ∃ t ∈ K.tets, f ⊆ t.verts.toFinset := by
  simp only [g2ActualFaces, Finset.mem_biUnion, List.mem_toFinset,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨t, ht, hsub, hc⟩
    exact ⟨hc, t, ht, hsub⟩
  · rintro ⟨hc, t, ht, hsub⟩
    exact ⟨t, ht, hsub, hc⟩

/-- The ambient boundary vanishes on each distinct pair of vertices.
Nonrepresented pairs have an empty incidence sum. -/
def g2ActualFaceCycle (K : Triangulation) (S : Finset Nat → ZMod 2) : Prop :=
  ∀ v x : Nat, v ≠ x →
    (∑ f ∈ (g2ActualFaces K).filter (fun f => v ∈ f ∧ x ∈ f), S f) = 0

private theorem g2_pair_ofDistinct (a b : Nat) (h : a ≠ b) :
    ({(LinkEdge.ofDistinct a b h).lo, (LinkEdge.ofDistinct a b h).hi} : Finset Nat) = {a,b} := by
  by_cases hab : a < b
  · simp [LinkEdge.ofDistinct, hab]
  · ext y
    simp [LinkEdge.ofDistinct, hab, or_comm]

private theorem g2_link_vertex_ne_center {K : Triangulation}
    (hcore : ClosedTriangulationCore K) {v x : Nat}
    (hx : x ∈ vertexLinkVertices K v) : v ≠ x := by
  obtain ⟨σ, hσ, hxσ⟩ := (mem_vertexLinkVertices_iff K v x).1 hx
  obtain ⟨τ, hτ, hExtract⟩ := (mem_vertexLinkTriangles_iff K v σ).1 hσ
  intro h
  exact (τ.linkTriangleAt?_vertex_not_mem v σ (hcore.1 τ hτ) hExtract) (h.symm ▸ hxσ)

private theorem g2_link_edge_face_mem {K : Triangulation}
    (hcore : ClosedTriangulationCore K) (v : Nat) (e : LinkEdge)
    (he : e ∈ vertexLinkEdges K hcore v) :
    ({v,e.lo,e.hi} : Finset Nat) ∈ g2ActualFaces K := by
  have hrep := (mem_vertexLinkEdges_iff K hcore v e).1 he
  have hc := e.RepresentedAt_center_ne K hcore v hrep
  obtain ⟨σ, hσ, heσ⟩ := hrep
  obtain ⟨τ, hτ, hExtract⟩ := (mem_vertexLinkTriangles_iff K v σ).1 hσ
  obtain ⟨hv, hlo, hhi⟩ := (τ.linkTriangleAt?_edge_iff v σ e hExtract hc.1.symm hc.2.symm).1 heσ
  apply (g2_mem_actualFaces_iff K _).2
  refine ⟨Finset.card_eq_three.mpr ⟨v,e.lo,e.hi,hc.1,hc.2,e.sorted.ne,rfl⟩, τ,hτ,?_⟩
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)

/-- The actual incidence sums are equal by a bijection, not merely modulo
an assumed link-cycle relation. -/
theorem g2_face_cycle_restriction_boundary_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K) (v : Nat)
    (S : Finset Nat → ZMod 2) (x : VertexLinkMod2Vertex K v) :
    vertexLinkMod2BoundaryOne K hcore v
      (fun e => S {v,e.1.lo,e.1.hi}) x =
      ∑ f ∈ (g2ActualFaces K).filter (fun f => v ∈ f ∧ x.1 ∈ f), S f := by
  classical
  let E := (vertexLinkEdges K hcore v).toFinset
  let A := E.filter (fun e => x.1 = e.lo ∨ x.1 = e.hi)
  let F := (g2ActualFaces K).filter (fun f => v ∈ f ∧ x.1 ∈ f)
  have hvx := g2_link_vertex_ne_center hcore (List.mem_toFinset.mp x.2)
  simp only [vertexLinkMod2BoundaryOne, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, vertexLinkMod2BoundaryOneMatrix]
  change (∑ e : ↥E, (if x.1 = e.1.lo ∨ x.1 = e.1.hi then 1 else 0) *
      S {v,e.1.lo,e.1.hi}) = ∑ f ∈ F, S f
  rw [Finset.univ_eq_attach E, Finset.sum_attach E (fun e : LinkEdge =>
    (if x.1 = e.lo ∨ x.1 = e.hi then 1 else 0) * S {v,e.lo,e.hi})]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  change (∑ e ∈ A, S {v,e.lo,e.hi}) = ∑ f ∈ F, S f
  refine Finset.sum_bij (fun e _ => ({v,e.lo,e.hi} : Finset Nat)) ?_ ?_ ?_ ?_
  · intro e he
    have h := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨g2_link_edge_face_mem hcore v e (List.mem_toFinset.mp h.1), ?_⟩
    refine ⟨by simp, ?_⟩
    rcases h.2 with h | h <;> simp [h]
  · intro e he d hd heq
    have he' := (mem_vertexLinkEdges_iff K hcore v e).1
      (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
    have hd' := (mem_vertexLinkEdges_iff K hcore v d).1
      (List.mem_toFinset.mp (Finset.mem_filter.mp hd).1)
    have hce := e.RepresentedAt_center_ne K hcore v he'
    have hcd := d.RepresentedAt_center_ne K hcore v hd'
    have hp : ({e.lo,e.hi} : Finset Nat) = {d.lo,d.hi} := by
      have h := congrArg (fun f : Finset Nat => f.erase v) heq
      have hen : v ∉ ({e.lo,e.hi} : Finset Nat) := by simp [hce.1, hce.2]
      have hdn : v ∉ ({d.lo,d.hi} : Finset Nat) := by simp [hcd.1, hcd.2]
      change (insert v ({e.lo,e.hi} : Finset Nat)).erase v =
        (insert v ({d.lo,d.hi} : Finset Nat)).erase v at h
      rw [Finset.erase_insert hen, Finset.erase_insert hdn] at h
      exact h
    have hl : e.lo = d.lo ∨ e.lo = d.hi := by
      have h : e.lo ∈ ({d.lo,d.hi} : Finset Nat) := by rw [← hp]; simp
      simpa using h
    have hh : e.hi = d.lo ∨ e.hi = d.hi := by
      have h : e.hi ∈ ({d.lo,d.hi} : Finset Nat) := by rw [← hp]; simp
      simpa using h
    have hle := e.sorted
    have hld := d.sorted
    have hlo : e.lo = d.lo := by omega
    have hhi : e.hi = d.hi := by omega
    cases e; cases d; simp_all
  · intro f hf
    have h := Finset.mem_filter.mp hf
    obtain ⟨hcard, τ, hτ, hsub⟩ := (g2_mem_actualFaces_iff K f).1 h.1
    have htwo : (f.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem h.2.1, hcard]
    obtain ⟨a,b,hab,hpair⟩ := Finset.card_eq_two.mp htwo
    have ha : a ∈ f.erase v := by rw [hpair]; simp
    have hb : b ∈ f.erase v := by rw [hpair]; simp
    have hav := (Finset.mem_erase.mp ha).1
    have hbv := (Finset.mem_erase.mp hb).1
    have hvτ := List.mem_toFinset.mp (hsub h.2.1)
    have haτ := List.mem_toFinset.mp (hsub (Finset.mem_erase.mp ha).2)
    have hbτ := List.mem_toFinset.mp (hsub (Finset.mem_erase.mp hb).2)
    obtain ⟨σ,hσ,hExtract⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
    let e := LinkEdge.ofDistinct a b hab
    have heσ : e.InTriangle σ := LinkEdge.ofDistinct_inTriangle σ a b hab
      ((τ.mem_linkTriangleAt?_iff v a σ hExtract hav).2 haτ)
      ((τ.mem_linkTriangleAt?_iff v b σ hExtract hbv).2 hbτ)
    have he : e ∈ vertexLinkEdges K hcore v :=
      (mem_vertexLinkEdges_iff K hcore v e).2 ⟨σ,hσ,heσ⟩
    have hxErase : x.1 ∈ f.erase v := Finset.mem_erase.mpr ⟨hvx.symm,h.2.2⟩
    rw [hpair] at hxErase
    have hxAB : x.1 = a ∨ x.1 = b := by simpa using hxErase
    have hxE : x.1 = e.lo ∨ x.1 = e.hi :=
      (LinkEdge.incident_ofDistinct_iff a b x.1 hab).2 hxAB
    refine ⟨e,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hxE⟩,?_⟩
    change insert v ({e.lo,e.hi} : Finset Nat) = f
    rw [show ({e.lo,e.hi} : Finset Nat) = {a,b} from g2_pair_ofDistinct a b hab,
      ← hpair, Finset.insert_erase h.2.1]
  · intro e he
    rfl

/-- A genuine ambient face 2-cycle restricts to a genuine link 1-cycle. -/
theorem g2_face_cycle_restricts_to_link_cycle_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K) (v : Nat)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    (fun e : VertexLinkMod2Edge K hcore v => S {v,e.1.lo,e.1.hi}) ∈
      LinearMap.ker (vertexLinkMod2BoundaryOne K hcore v) := by
  apply LinearMap.mem_ker.mpr
  funext x
  change vertexLinkMod2BoundaryOne K hcore v (fun e => S {v,e.1.lo,e.1.hi}) x = 0
  rw [g2_face_cycle_restriction_boundary_candidate hcore v S x]
  exact hS v x.1 (g2_link_vertex_ne_center hcore (List.mem_toFinset.mp x.2))

/-- Local potentials now exist for every vertex of an actual ambient 2-cycle. -/
theorem g2_local_tet_potential_of_face_cycle_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    {v : Nat} (hv : v ∈ vertexSupport K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ B : Tet → ZMod 2, ∀ (e : VertexLinkMod2Edge K hcore v) (τ ρ : Tet),
      τ ∈ K.tets → ρ ∈ K.tets → τ ≠ ρ →
      v ∈ τ.verts → e.1.lo ∈ τ.verts → e.1.hi ∈ τ.verts →
      v ∈ ρ.verts → e.1.lo ∈ ρ.verts → e.1.hi ∈ ρ.verts →
      B τ + B ρ = S {v,e.1.lo,e.1.hi} :=
  g2_local_tet_potential_of_link_cycle_candidate hcore hM hv
    (fun e => S {v,e.1.lo,e.1.hi})
    (g2_face_cycle_restricts_to_link_cycle_candidate hcore v S hS)

#print axioms g2_mem_actualFaces_iff
#print axioms g2_face_cycle_restriction_boundary_candidate
#print axioms g2_face_cycle_restricts_to_link_cycle_candidate
#print axioms g2_local_tet_potential_of_face_cycle_candidate
end Poincare
