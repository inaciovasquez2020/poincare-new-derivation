/-!
Actual edge-star transition weights, using verified ambient face-cycle
restriction and the repository's raw vertex-link star connectedness.
Append after G2FaceCycleRestrictionCandidate.lean, with initial import
Poincare.TriangulationTopologicalManifoldVertexLinkStarConnectedness.
Parent: ab546290a9a32a1911d11cae386ea7fe817d7132. Lean NOT_RUN.
No global simple connectivity is used in this file.
-/
namespace Poincare

/-- Local face equation written directly on ambient vertex triples. -/
def g2LocalFacePotentials (K : Triangulation) (S : Finset Nat → ZMod 2)
    (b : Nat → Tet → ZMod 2) : Prop :=
  ∀ v x y : Nat, v ≠ x → v ≠ y → x ≠ y →
    ∀ τ ρ : Tet, τ ∈ K.tets → ρ ∈ K.tets → τ ≠ ρ →
    v ∈ τ.verts → x ∈ τ.verts → y ∈ τ.verts →
    v ∈ ρ.verts → x ∈ ρ.verts → y ∈ ρ.verts →
    b v τ + b v ρ = S {v,x,y}

/-- Simultaneously choose the verified local potentials at all vertices. -/
theorem g2_local_face_potentials_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ b : Nat → Tet → ZMod 2, g2LocalFacePotentials K S b := by
  classical
  let b (v : Nat) : Tet → ZMod 2 :=
    if hv : v ∈ vertexSupport K then
      Classical.choose (g2_local_tet_potential_of_face_cycle_candidate hcore hM hv S hS)
    else fun _ => 0
  refine ⟨b, ?_⟩
  intro v x y hvx hvy hxy τ ρ hτ hρ hne hvτ hxτ hyτ hvρ hxρ hyρ
  have hv : v ∈ vertexSupport K := (mem_vertexSupport_iff K v).2 (by
    unfold allVerts
    exact List.mem_flatMap.mpr ⟨τ,hτ,hvτ⟩)
  obtain ⟨σ,hσ,hExtract⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
  let e := LinkEdge.ofDistinct x y hxy
  have heσ : e.InTriangle σ := LinkEdge.ofDistinct_inTriangle σ x y hxy
    ((τ.mem_linkTriangleAt?_iff v x σ hExtract hvx.symm).2 hxτ)
    ((τ.mem_linkTriangleAt?_iff v y σ hExtract hvy.symm).2 hyτ)
  have he : e ∈ vertexLinkEdges K hcore v :=
    (mem_vertexLinkEdges_iff K hcore v e).2 ⟨σ,hσ,heσ⟩
  let E : VertexLinkMod2Edge K hcore v := ⟨e,List.mem_toFinset.mpr he⟩
  have hp : ({e.lo,e.hi} : Finset Nat) = {x,y} := g2_pair_ofDistinct x y hxy
  have hlo : e.lo = x ∨ e.lo = y := by
    have h : e.lo ∈ ({x,y} : Finset Nat) := by rw [← hp]; simp
    simpa using h
  have hhi : e.hi = x ∨ e.hi = y := by
    have h : e.hi ∈ ({x,y} : Finset Nat) := by rw [← hp]; simp
    simpa using h
  have hface : ({v,e.lo,e.hi} : Finset Nat) = {v,x,y} :=
    congrArg (insert v) hp
  have hh := Classical.choose_spec
    (g2_local_tet_potential_of_face_cycle_candidate hcore hM hv S hS) E τ ρ hτ hρ hne
    hvτ (hlo.elim (fun h => h.symm ▸ hxτ) (fun h => h.symm ▸ hyτ))
    (hhi.elim (fun h => h.symm ▸ hxτ) (fun h => h.symm ▸ hyτ))
    hvρ (hlo.elim (fun h => h.symm ▸ hxρ) (fun h => h.symm ▸ hyρ))
    (hhi.elim (fun h => h.symm ▸ hxρ) (fun h => h.symm ▸ hyρ))
  change _ + _ = S {v,e.lo,e.hi} at hh
  rw [hface] at hh
  simpa only [b, dif_pos hv] using hh

/-- Transition sums are independent of the actual tetrahedron containing
an edge; the path used is the raw star path preserving that edge. -/
theorem g2_edge_star_transition_invariant_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (S : Finset Nat → ZMod 2) (b : Nat → Tet → ZMod 2)
    (hb : g2LocalFacePotentials K S b)
    {v x : Nat} (hvx : v ≠ x) {τ ρ : Tet}
    (hτ : τ ∈ K.tets) (hρ : ρ ∈ K.tets)
    (hvτ : v ∈ τ.verts) (hxτ : x ∈ τ.verts)
    (hvρ : v ∈ ρ.verts) (hxρ : x ∈ ρ.verts) :
    b v τ + b x τ = b v ρ + b x ρ := by
  classical
  obtain ⟨σ,hσ,hτσ⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
  obtain ⟨η,hη,hρη⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v ρ hρ hvρ
  have hxσ := (τ.mem_linkTriangleAt?_iff v x σ hτσ hvx.symm).2 hxτ
  have hxη := (ρ.mem_linkTriangleAt?_iff v x η hρη hvx.symm).2 hxρ
  have hrep : VertexLinkVertexRepresented K v x := ⟨σ,hσ,hxσ⟩
  let lift (s : LinkTriangle) : Tet :=
    if hs : s ∈ vertexLinkTriangles K v then
      Classical.choose ((mem_vertexLinkTriangles_iff K v s).1 hs)
    else τ
  have hlift (s : LinkTriangle) (hs : s ∈ vertexLinkTriangles K v) :
      lift s ∈ K.tets ∧ (lift s).linkTriangleAt? v = some s := by
    simpa only [lift, dif_pos hs] using
      (Classical.choose_spec ((mem_vertexLinkTriangles_iff K v s).1 hs))
  have hτσ' : lift σ = τ :=
    g2_link_extraction_injective_candidate hcore (hlift σ hσ).1 hτ (hlift σ hσ).2 hτσ
  have hρη' : lift η = ρ :=
    g2_link_extraction_injective_candidate hcore (hlift η hη).1 hρ (hlift η hη).2 hρη
  let F (s : LinkTriangle) := b v (lift s) + b x (lift s)
  have hstep {s t : LinkTriangle} (hst : VertexLinkStarAdjacent K v x s t) : F s = F t := by
    obtain ⟨hs,ht,y,hyx,hys,hyt⟩ := hst
    have hs' := (mem_vertexLinkStarTriangles_iff K v x s).1 hs
    have ht' := (mem_vertexLinkStarTriangles_iff K v x t).1 ht
    have hls := hlift s hs'.1
    have hlt := hlift t ht'.1
    have hvls : v ∈ (lift s).verts := by
      rw [← (lift s).linkTriangleAt?_isSome_iff v]
      simp [hls.2]
    have hvlt : v ∈ (lift t).verts := by
      rw [← (lift t).linkTriangleAt?_isSome_iff v]
      simp [hlt.2]
    have hyv : y ≠ v := by
      intro h
      exact ((lift s).linkTriangleAt?_vertex_not_mem v s (hcore.1 _ hls.1) hls.2) (h ▸ hys)
    have hxls := ((lift s).mem_linkTriangleAt?_iff v x s hls.2 hvx.symm).1 hs'.2
    have hxlt := ((lift t).mem_linkTriangleAt?_iff v x t hlt.2 hvx.symm).1 ht'.2
    have hyls := ((lift s).mem_linkTriangleAt?_iff v y s hls.2 hyv).1 hys
    have hylt := ((lift t).mem_linkTriangleAt?_iff v y t hlt.2 hyv).1 hyt
    by_cases heq : lift s = lift t
    · simp only [F, heq]
    have h1 := hb v x y hvx hyv.symm hyx.symm (lift s) (lift t)
      hls.1 hlt.1 heq hvls hxls hyls hvlt hxlt hylt
    have h2 := hb x v y hvx.symm hyx.symm hyv.symm (lift s) (lift t)
      hls.1 hlt.1 heq hxls hvls hyls hxlt hvlt hylt
    have hface : ({x,v,y} : Finset Nat) = {v,x,y} := by
      ext z; simp [or_left_comm, or_comm, or_assoc]
    rw [hface] at h2
    have hz : F s + F t = 0 := by
      change (b v (lift s) + b x (lift s)) + (b v (lift t) + b x (lift t)) = 0
      calc
        _ = (b v (lift s) + b v (lift t)) + (b x (lift s) + b x (lift t)) := by abel
        _ = 0 := by rw [h1,h2,CharTwo.add_self_eq_zero]
    calc
      F s = F s + (F t + F t) := by rw [CharTwo.add_self_eq_zero,add_zero]
      _ = (F s + F t) + F t := by abel
      _ = F t := by rw [hz,zero_add]
  have hp := vertexLinkStarConnected_of_topologicalThreeManifold K hcore hM hrep σ
    ((mem_vertexLinkStarTriangles_iff K v x σ).2 ⟨hσ,hxσ⟩) η
    ((mem_vertexLinkStarTriangles_iff K v x η).2 ⟨hη,hxη⟩)
  have hF : F σ = F η := Relation.ReflTransGen.trans_induction_on
    (motive := fun {a c} _ => F a = F c) hp
    (fun _ => rfl) (fun h => hstep h) (fun _ _ ih₁ ih₂ => ih₁.trans ih₂)
  simpa only [F,hτσ',hρη'] using hF

/-- The edge-star transition sums give a genuine ambient primal cocycle,
with its local potential formula on every represented pair. -/
theorem g2_face_cycle_transition_cocycle_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ (b : Nat → Tet → ZMod 2) (w : Nat → Nat → ZMod 2),
      g2LocalFacePotentials K S b ∧
      (∀ v, w v v = 0) ∧ (∀ v x, w v x = w x v) ∧
      (∀ τ ∈ K.tets, ∀ v x, v ∈ τ.verts → x ∈ τ.verts →
        w v x = b v τ + b x τ) ∧
      (∀ τ ∈ K.tets, ∀ v x y, v ∈ τ.verts → x ∈ τ.verts → y ∈ τ.verts →
        w v x + w x y + w y v = 0) := by
  classical
  obtain ⟨b,hb⟩ := g2_local_face_potentials_candidate hcore hM S hS
  let C (v x : Nat) : Prop := ∃ τ ∈ K.tets, v ∈ τ.verts ∧ x ∈ τ.verts
  let w (v x : Nat) : ZMod 2 := if h : C v x then
    b v (Classical.choose h) + b x (Classical.choose h) else 0
  have hw (τ : Tet) (hτ : τ ∈ K.tets) (v x : Nat)
      (hv : v ∈ τ.verts) (hx : x ∈ τ.verts) : w v x = b v τ + b x τ := by
    have h : C v x := ⟨τ,hτ,hv,hx⟩
    simp only [w,dif_pos h]
    by_cases hvx : v = x
    · subst x; simp only [CharTwo.add_self_eq_zero]
    · have hc := Classical.choose_spec h
      exact g2_edge_star_transition_invariant_candidate hcore hM S b hb hvx
        hc.1 hτ hc.2.1 hc.2.2 hv hx
  refine ⟨b,w,hb,?_,?_,hw,?_⟩
  · intro v
    by_cases h : C v v
    · obtain ⟨τ,hτ,hv,_⟩ := h
      rw [hw τ hτ v v hv hv,CharTwo.add_self_eq_zero]
    · simp only [w,dif_neg h]
  · intro v x
    by_cases h : C v x
    · obtain ⟨τ,hτ,hv,hx⟩ := h
      rw [hw τ hτ v x hv hx,hw τ hτ x v hx hv,add_comm]
    · have h' : ¬ C x v := by
        rintro ⟨τ,hτ,hx,hv⟩
        exact h ⟨τ,hτ,hv,hx⟩
      simp only [w,dif_neg h,dif_neg h']
  · intro τ hτ v x y hv hx hy
    rw [hw τ hτ v x hv hx,hw τ hτ x y hx hy,hw τ hτ y v hy hv]
    calc
      _ = (b v τ + b v τ) + (b x τ + b x τ) + (b y τ + b y τ) := by abel
      _ = 0 := by simp only [CharTwo.add_self_eq_zero,add_zero]

#print axioms g2_local_face_potentials_candidate
#print axioms g2_edge_star_transition_invariant_candidate
#print axioms g2_face_cycle_transition_cocycle_candidate
end Poincare
