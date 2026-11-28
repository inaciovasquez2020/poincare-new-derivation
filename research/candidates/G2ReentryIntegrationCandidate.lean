/-!
Reentry integration at parent 58fa12c00338d314ba4c4d1fbdc5ac83a66a00ae.
Append after G2GlobalParityCandidate.lean with the additional initial import
Poincare.GlobalMove32WitnessedSourceFaceReentry.
NOT_RUN: kernel verification required. This uses the actual common-face
potential theorem, not a new dual-CW comparison or an assumed separation.
-/
namespace Poincare
open scoped BigOperators

/-- Four formal triangular faces of a tetrahedral boundary. -/
def g2ReentrySphere (a b c q : Nat) (f : Finset Nat) : ZMod 2 :=
  (if f = {a,b,c} then 1 else 0) + (if f = {a,b,q} then 1 else 0) +
  (if f = {a,c,q} then 1 else 0) + (if f = {b,c,q} then 1 else 0)

/-- The four-face chain is an actual ambient cycle whenever its four
faces are represented. No ambient tetrahedron on these labels is assumed. -/
theorem g2_reentry_sphere_cycle_candidate
    {K : Triangulation} (a b c q : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (haq : a ≠ q)
    (hbc : b ≠ c) (hbq : b ≠ q) (hcq : c ≠ q)
    (h0 : ({a,b,c} : Finset Nat) ∈ g2ActualFaces K)
    (h1 : ({a,b,q} : Finset Nat) ∈ g2ActualFaces K)
    (h2 : ({a,c,q} : Finset Nat) ∈ g2ActualFaces K)
    (h3 : ({b,c,q} : Finset Nat) ∈ g2ActualFaces K) :
    g2ActualFaceCycle K (g2ReentrySphere a b c q) := by
  intro v x hvx
  simp only [g2ReentrySphere, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_filter, h0,h1,h2,h3,true_and,Finset.mem_insert,Finset.mem_singleton]
  have hcases (z : Nat) : z = a ∨ z = b ∨ z = c ∨ z = q ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ q) := by tauto
  rcases hcases v with rfl | rfl | rfl | rfl | hvout <;>
    rcases hcases x with rfl | rfl | rfl | rfl | hxout <;>
    simp_all [eq_comm, CharTwo.add_self_eq_zero]

private theorem g2_reentry_sphere_marked (a b c q : Nat)
    (haq : a ≠ q) (hbq : b ≠ q) (hcq : c ≠ q) :
    g2ReentrySphere a b c q {a,b,c} = 1 := by
  have hn : q ∉ ({a,b,c} : Finset Nat) := by
    simp [haq.symm,hbq.symm,hcq.symm]
  have h1 : ({a,b,c} : Finset Nat) ≠ {a,b,q} := by
    intro h; exact hn (h.symm ▸ (show q ∈ ({a,b,q} : Finset Nat) by simp))
  have h2 : ({a,b,c} : Finset Nat) ≠ {a,c,q} := by
    intro h; exact hn (h.symm ▸ (show q ∈ ({a,c,q} : Finset Nat) by simp))
  have h3 : ({a,b,c} : Finset Nat) ≠ {b,c,q} := by
    intro h; exact hn (h.symm ▸ (show q ∈ ({b,c,q} : Finset Nat) by simp))
  simp [g2ReentrySphere,h1,h2,h3]

private theorem g2_reentry_sphere_zero_at_external (a b c q z u w : Nat)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzq : z ≠ q) :
    g2ReentrySphere a b c q {z,u,w} = 0 := by
  have hz : z ∈ ({z,u,w} : Finset Nat) := by simp
  have h1 : ({z,u,w} : Finset Nat) ≠ {a,b,c} := by
    intro h; rw [h] at hz; simp [hza,hzb,hzc] at hz
  have h2 : ({z,u,w} : Finset Nat) ≠ {a,b,q} := by
    intro h; rw [h] at hz; simp [hza,hzb,hzq] at hz
  have h3 : ({z,u,w} : Finset Nat) ≠ {a,c,q} := by
    intro h; rw [h] at hz; simp [hza,hzc,hzq] at hz
  have h4 : ({z,u,w} : Finset Nat) ≠ {b,c,q} := by
    intro h; rw [h] at hz; simp [hzb,hzc,hzq] at hz
  simp [g2ReentrySphere,h1,h2,h3,h4]

-- Same extraction as the existing private sharesEdge_exists_linkEdge in
-- VertexLinkMod2BoundaryTwoRank.lean; repeated here to keep the interface local.
private theorem g2_reentry_shared_link_edge
    {σ ρ : LinkTriangle} (h : σ.SharesEdge ρ) :
    ∃ e : LinkEdge, e.InTriangle σ ∧ e.InTriangle ρ := by
  unfold LinkTriangle.SharesEdge LinkTriangle.commonVertexCount at h
  let l := σ.verts.eraseDups.filter (fun x => ρ.verts.contains x)
  have hl : 2 ≤ l.length := h
  obtain ⟨a, b, t, heq⟩ : ∃ a b t, l = a :: b :: t := by
    cases hlst : l with
    | nil => simp [hlst] at hl
    | cons a l =>
      cases hlst2 : l with
      | nil => simp [hlst, hlst2] at hl
      | cons b t => exact ⟨a, b, t, rfl⟩
  have hab : a ≠ b := by
    have hn : l.Nodup := (nodup_eraseDups_nat σ.verts).filter _
    rw [heq] at hn
    simp_all
  let e := LinkEdge.ofDistinct a b hab
  refine ⟨e, LinkEdge.ofDistinct_inTriangle σ a b hab ?_ ?_,
    LinkEdge.ofDistinct_inTriangle ρ a b hab ?_ ?_⟩
  · have hm : a ∈ l := by rw [heq]; simp
    exact List.mem_eraseDups.1 (List.mem_filter.1 hm).1
  · have hm : b ∈ l := by rw [heq]; simp
    exact List.mem_eraseDups.1 (List.mem_filter.1 hm).1
  · have hm : a ∈ l := by rw [heq]; simp
    simpa using (List.mem_filter.1 hm).2
  · have hm : b ∈ l := by rw [heq]; simp
    simpa using (List.mem_filter.1 hm).2

/-- A common-face potential is constant throughout the star of any
vertex on whose incident triangles the face chain has zero coefficient. -/
theorem g2_reentry_potential_constant_star_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (S : Finset Nat → ZMod 2) (B : Tet → ZMod 2)
    (hB : g2LocalFacePotentials K S (fun _ => B))
    {v : Nat} (hzero : ∀ x y : Nat, S {v,x,y} = 0)
    {τ ρ : Tet} (hτ : τ ∈ K.tets) (hρ : ρ ∈ K.tets)
    (hvτ : v ∈ τ.verts) (hvρ : v ∈ ρ.verts) : B τ = B ρ := by
  classical
  have hv : v ∈ vertexSupport K := (mem_vertexSupport_iff K v).2 (by
    unfold allVerts
    exact List.mem_flatMap.mpr ⟨τ,hτ,hvτ⟩)
  obtain ⟨σ,hσ,hτσ⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
  obtain ⟨η,hη,hρη⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v ρ hρ hvρ
  let lift (s : LinkTriangle) : Tet :=
    if hs : s ∈ vertexLinkTriangles K v then
      Classical.choose ((mem_vertexLinkTriangles_iff K v s).1 hs)
    else τ
  have hlift (s : LinkTriangle) (hs : s ∈ vertexLinkTriangles K v) :
      lift s ∈ K.tets ∧ (lift s).linkTriangleAt? v = some s := by
    simpa only [lift,dif_pos hs] using
      (Classical.choose_spec ((mem_vertexLinkTriangles_iff K v s).1 hs))
  have hτσ' : lift σ = τ :=
    g2_link_extraction_injective_candidate hcore (hlift σ hσ).1 hτ (hlift σ hσ).2 hτσ
  have hρη' : lift η = ρ :=
    g2_link_extraction_injective_candidate hcore (hlift η hη).1 hρ (hlift η hη).2 hρη
  have hstep {s t : LinkTriangle} (hst : VertexLinkAdjacent K v s t) :
      B (lift s) = B (lift t) := by
    obtain ⟨hs,ht,hshare⟩ := hst
    obtain ⟨e,heS,heT⟩ := hshare.elim g2_reentry_shared_link_edge
      (fun h => by
        obtain ⟨e,heT,heS⟩ := g2_reentry_shared_link_edge h
        exact ⟨e,heS,heT⟩)
    have hrep : e.RepresentedAt K v := ⟨s,hs,heS⟩
    have hc := e.RepresentedAt_center_ne K hcore v hrep
    have hls := hlift s hs
    have hlt := hlift t ht
    obtain ⟨hvs,hxs,hys⟩ :=
      ((lift s).linkTriangleAt?_edge_iff v s e hls.2 hc.1.symm hc.2.symm).1 heS
    obtain ⟨hvt,hxt,hyt⟩ :=
      ((lift t).linkTriangleAt?_edge_iff v t e hlt.2 hc.1.symm hc.2.symm).1 heT
    by_cases heq : lift s = lift t
    · rw [heq]
    have hz : B (lift s) + B (lift t) = 0 := by
      have h := hB v e.lo e.hi hc.1 hc.2 e.sorted.ne (lift s) (lift t)
        hls.1 hlt.1 heq hvs hxs hys hvt hxt hyt
      exact h.trans (hzero e.lo e.hi)
    calc
      B (lift s) = B (lift s) + (B (lift t) + B (lift t)) := by
        rw [CharTwo.add_self_eq_zero,add_zero]
      _ = (B (lift s) + B (lift t)) + B (lift t) := by abel
      _ = B (lift t) := by rw [hz,zero_add]
  have hp := vertexLinkConnected_of_topologicalThreeManifold K hcore hM hv σ hσ η hη
  have he : B (lift σ) = B (lift η) := Relation.ReflTransGen.trans_induction_on
    (motive := fun {a c} _ => B (lift a) = B (lift c)) hp
    (fun _ => rfl) (fun h => hstep h) (fun _ _ ih₁ ih₂ => ih₁.trans ih₂)
  simpa only [hτσ',hρη'] using he

private theorem g2_reentry_face_mem {K : Triangulation} {a b c : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t : Tet} (ht : t ∈ K.tets) (ha : a ∈ t.verts) (hb : b ∈ t.verts)
    (hc : c ∈ t.verts) : ({a,b,c} : Finset Nat) ∈ g2ActualFaces K := by
  apply (g2_mem_actualFaces_iff K _).2
  refine ⟨Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩,t,ht,?_⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)

/-- Stronger raw obstruction: a nonself complementary edge across a
represented source face cannot exist, without assuming its incidence is three. -/
theorem g2_no_nonself_complement_edge_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (s : Move32Site) (hs : s.RealizedIn K)
    {τ ρ σ : Tet} {x y : Nat}
    (hτ : τ ∈ K.tets) (hρ : ρ ∈ K.tets) (hne : ¬ SameTetVertices τ ρ)
    (haτ : s.a ∈ τ.verts) (hbτ : s.b ∈ τ.verts) (hcτ : s.c ∈ τ.verts)
    (haρ : s.a ∈ ρ.verts) (hbρ : s.b ∈ ρ.verts) (hcρ : s.c ∈ ρ.verts)
    (hxτ : x ∈ τ.verts) (hxABC : x ∉ [s.a,s.b,s.c])
    (hyρ : y ∈ ρ.verts) (hyABC : y ∉ [s.a,s.b,s.c]) (hxy : x ≠ y)
    (hσ : σ ∈ K.tets) (hxσ : x ∈ σ.verts) (hyσ : y ∈ σ.verts)
    (hnonself : ¬ ((x = s.d ∧ y = s.e) ∨ (x = s.e ∧ y = s.d))) : False := by
  have hfive := hcore.move32Site_distinct s hs
  have hdistinct : s.a ≠ s.b ∧ s.a ≠ s.c ∧ s.b ≠ s.c ∧
      s.a ≠ s.d ∧ s.b ≠ s.d ∧ s.c ≠ s.d ∧
      s.a ≠ s.e ∧ s.b ≠ s.e ∧ s.c ≠ s.e ∧ s.d ≠ s.e := by
    simp at hfive
    tauto
  obtain ⟨hab,hac,hbc,had,hbd,hcd,hae,hbe,hce,hde⟩ := hdistinct
  have hq : ∃ q : Nat, (q = s.d ∨ q = s.e) ∧ x ≠ q ∧ y ≠ q := by
    by_cases hd : x = s.d ∨ y = s.d
    · by_cases he : x = s.e ∨ y = s.e
      · rcases hd with hd | hd <;> rcases he with he | he <;> aesop
      · exact ⟨s.e,Or.inr rfl,fun h => he (Or.inl h),fun h => he (Or.inr h)⟩
    · exact ⟨s.d,Or.inl rfl,fun h => hd (Or.inl h),fun h => hd (Or.inr h)⟩
  obtain ⟨q,hq,hxq,hyq⟩ := hq
  have haq : s.a ≠ q := hq.elim (fun h => h.symm ▸ had) (fun h => h.symm ▸ hae)
  have hbq : s.b ≠ q := hq.elim (fun h => h.symm ▸ hbd) (fun h => h.symm ▸ hbe)
  have hcq : s.c ≠ q := hq.elim (fun h => h.symm ▸ hcd) (fun h => h.symm ▸ hce)
  obtain ⟨⟨t0,ht0,he0⟩,⟨t1,ht1,he1⟩,⟨t2,ht2,he2⟩⟩ := hs
  have h0 := g2_reentry_face_mem hab hac hbc hτ haτ hbτ hcτ
  have h1 := g2_reentry_face_mem hab haq hbq ht0
    ((he0 s.a).2 (by simp [Move32Site.targetTet₀,Tet.verts]))
    ((he0 s.b).2 (by simp [Move32Site.targetTet₀,Tet.verts]))
    ((he0 q).2 (by simp [Move32Site.targetTet₀,Tet.verts]; tauto))
  have h2 := g2_reentry_face_mem hac haq hcq ht1
    ((he1 s.a).2 (by simp [Move32Site.targetTet₁,Tet.verts]))
    ((he1 s.c).2 (by simp [Move32Site.targetTet₁,Tet.verts]))
    ((he1 q).2 (by simp [Move32Site.targetTet₁,Tet.verts]; tauto))
  have h3 := g2_reentry_face_mem hbc hbq hcq ht2
    ((he2 s.b).2 (by simp [Move32Site.targetTet₂,Tet.verts]))
    ((he2 s.c).2 (by simp [Move32Site.targetTet₂,Tet.verts]))
    ((he2 q).2 (by simp [Move32Site.targetTet₂,Tet.verts]; tauto))
  let S := g2ReentrySphere s.a s.b s.c q
  have hS : g2ActualFaceCycle K S :=
    g2_reentry_sphere_cycle_candidate s.a s.b s.c q hab hac haq hbc hbq hcq h0 h1 h2 h3
  obtain ⟨B,hB⟩ := g2_global_face_potential_candidate hcore hM hSC S hS
  have hlocal : g2LocalFacePotentials K S (fun _ => B) := hB
  have hzeroX : ∀ u w : Nat, S {x,u,w} = 0 := by
    intro u w
    have h : x ≠ s.a ∧ x ≠ s.b ∧ x ≠ s.c := by simpa using hxABC
    exact g2_reentry_sphere_zero_at_external s.a s.b s.c q x u w h.1 h.2.1 h.2.2 hxq
  have hzeroY : ∀ u w : Nat, S {y,u,w} = 0 := by
    intro u w
    have h : y ≠ s.a ∧ y ≠ s.b ∧ y ≠ s.c := by simpa using hyABC
    exact g2_reentry_sphere_zero_at_external s.a s.b s.c q y u w h.1 h.2.1 h.2.2 hyq
  have hτσ := g2_reentry_potential_constant_star_candidate hcore hM S B hlocal
    hzeroX hτ hσ hxτ hxσ
  have hσρ := g2_reentry_potential_constant_star_candidate hcore hM S B hlocal
    hzeroY hσ hρ hyσ hyρ
  have hτρ : τ ≠ ρ := by
    intro he; subst ρ; exact hne (fun _ => Iff.rfl)
  have hodd := hB s.a s.b s.c hab hac hbc τ ρ hτ hρ hτρ haτ hbτ hcτ haρ hbρ hcρ
  have hmark : S {s.a,s.b,s.c} = 1 := g2_reentry_sphere_marked s.a s.b s.c q haq hbq hcq
  rw [hτσ.trans hσρ,CharTwo.add_self_eq_zero,hmark] at hodd
  exact zero_ne_one hodd

/-- Actual witnessed reentry is impossible in the simply connected manifold
branch. In particular no repeated witnessed reentry is required. -/
theorem g2_no_witnessed_reentry_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (s t : Move32Site) (hs : s.RealizedIn K) :
    ¬ Move32SourceFaceWitnessedReentry K s t := by
  rintro ⟨τ,ρ,x,y,σ,hτ,hρ,hne,haτ,hbτ,hcτ,haρ,hbρ,hcρ,hxτ,hxABC,
    hyρ,hyABC,hxy,hσ,hxσ,hyσ,hnonself,_hd,_he,_hrealized,_hthree,_hobs⟩
  exact g2_no_nonself_complement_edge_candidate hcore hM hSC s hs hτ hρ hne
    haτ hbτ hcτ haρ hbρ hcρ hxτ hxABC hyρ hyABC hxy hσ hxσ hyσ hnonself

#print axioms g2_reentry_sphere_cycle_candidate
#print axioms g2_reentry_potential_constant_star_candidate
#print axioms g2_no_nonself_complement_edge_candidate
#print axioms g2_no_witnessed_reentry_candidate
end Poincare
