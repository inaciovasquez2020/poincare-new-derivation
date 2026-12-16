namespace Poincare

/-- In a degree-two star, two distinct nonself neighbors exhaust all
nonself neighbors. Reflexive adjacency causes no difficulty. -/
private theorem g3_star_neighbor_exhaustion
    {K : Triangulation} {v x : Nat}
    (hdeg : VertexLinkStarDegreeTwo K v x)
    {p q r w : LinkTriangle}
    (hp : p ∈ vertexLinkStarTriangles K v x)
    (hqp : q ≠ p) (hrp : r ≠ p) (hqr : q ≠ r)
    (hq : VertexLinkStarAdjacent K v x p q)
    (hr : VertexLinkStarAdjacent K v x p r)
    (hw : VertexLinkStarAdjacent K v x p w) :
    w = p ∨ w = q ∨ w = r := by
  by_cases hwp : w = p
  · exact Or.inl hwp
  obtain ⟨u, t, _, _, _, _, _, hall⟩ := hdeg p hp
  have hqu := hall q hqp hq
  have hru := hall r hrp hr
  have hwu := hall w hwp hw
  rcases hqu with hqu | hqu <;> rcases hru with hru | hru <;>
    rcases hwu with hwu | hwu <;> aesop

/-- A represented three-cycle in a connected degree-two edge link is the
whole edge link. The connectedness hypothesis is essential. -/
theorem g3_triangle_star_exhaustion
    {K : Triangulation} {v x : Nat}
    (hconn : VertexLinkStarConnected K v x)
    (hdeg : VertexLinkStarDegreeTwo K v x)
    {p q r : LinkTriangle}
    (hp : p ∈ vertexLinkStarTriangles K v x)
    (hq : q ∈ vertexLinkStarTriangles K v x)
    (hr : r ∈ vertexLinkStarTriangles K v x)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpqA : VertexLinkStarAdjacent K v x p q)
    (hprA : VertexLinkStarAdjacent K v x p r)
    (hqrA : VertexLinkStarAdjacent K v x q r) :
    ∀ w ∈ vertexLinkStarTriangles K v x, w = p ∨ w = q ∨ w = r := by
  have hclosed : ∀ {u w : LinkTriangle},
      VertexLinkStarAdjacent K v x u w →
      (u = p ∨ u = q ∨ u = r) → (w = p ∨ w = q ∨ w = r) := by
    intro u w hstep hu
    rcases hu with hu | hu | hu
    · subst u
      exact g3_star_neighbor_exhaustion hdeg hp hpq.symm hpr.symm hqr
        hpqA hprA hstep
    · subst u
      have h := g3_star_neighbor_exhaustion hdeg hq hpq hqr.symm hpr
        (VertexLinkStarAdjacent.symm K v x p q hpqA) hqrA hstep
      tauto
    · subst u
      have h := g3_star_neighbor_exhaustion hdeg hr hpr hqr hpq
        (VertexLinkStarAdjacent.symm K v x p r hprA)
        (VertexLinkStarAdjacent.symm K v x q r hqrA) hstep
      tauto
  intro w hw
  have hpath := hconn p hp w hw
  induction hpath with
  | refl => exact Or.inl rfl
  | tail _ hstep ih => exact hclosed hstep (ih hstep.1)

private theorem g3_same_of_equal_link_extract
    {v : Nat} {t u : Tet} {p : LinkTriangle}
    (ht : t.linkTriangleAt? v = some p)
    (hu : u.linkTriangleAt? v = some p) :
    SameTetVertices t u := by
  have hvt := (t.linkTriangleAt?_isSome_iff v).1 (by simp [ht])
  have hvu := (u.linkTriangleAt?_isSome_iff v).1 (by simp [hu])
  intro y
  by_cases hy : y = v
  · subst y
    exact ⟨fun _ => hvu, fun _ => hvt⟩
  · exact ((t.mem_linkTriangleAt?_iff v y p ht hy).symm).trans
      (u.mem_linkTriangleAt?_iff v y p hu hy)

/-- The three explicit source tetrahedra already form a closed cycle
in the edge link. In a genuine closed 3-manifold, no tetrahedron in
the survivor list can contain that edge. -/
theorem g3_two_face_star_saturated
    (s : Move32Site) (rest : List Tet)
    (hd : [s.a,s.b,s.c,s.d,s.e].Nodup)
    (hcore : ClosedTriangulationCore
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: rest})
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: rest}) :
    ∀ t ∈ rest, ¬ (s.d ∈ t.verts ∧ s.e ∈ t.verts) := by
  let K : Triangulation :=
    {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: rest}
  have hdist :
      s.d ≠ s.a ∧ s.d ≠ s.b ∧ s.d ≠ s.c ∧ s.e ≠ s.d ∧
      s.a ≠ s.e ∧ s.b ≠ s.e ∧ s.c ≠ s.e ∧ s.a ≠ s.b ∧ s.b ≠ s.c := by
    simp at hd
    aesop
  rcases hdist with ⟨hda,hdb,hdc,hed,hae,hbe,hce,hab,hbc⟩
  let p : LinkTriangle := ⟨s.a,s.b,s.e⟩
  let q : LinkTriangle := ⟨s.a,s.c,s.e⟩
  let r : LinkTriangle := ⟨s.b,s.c,s.e⟩
  have h0 : s.targetTet₀.linkTriangleAt? s.d = some p := by
    simp [Move32Site.targetTet₀, Tet.linkTriangleAt?, hda, hdb, p]
  have h1 : s.targetTet₁.linkTriangleAt? s.d = some q := by
    simp [Move32Site.targetTet₁, Tet.linkTriangleAt?, hda, hdc, q]
  have h2 : s.targetTet₂.linkTriangleAt? s.d = some r := by
    simp [Move32Site.targetTet₂, Tet.linkTriangleAt?, hdb, hdc, r]
  have hm0 : s.targetTet₀ ∈ K.tets := by simp [K]
  have hm1 : s.targetTet₁ ∈ K.tets := by simp [K]
  have hm2 : s.targetTet₂ ∈ K.tets := by simp [K]
  have hp := (mem_vertexLinkStarTriangles_iff K s.d s.e p).2
    ⟨(mem_vertexLinkTriangles_iff K s.d p).2 ⟨s.targetTet₀,hm0,h0⟩,
      by simp [p,LinkTriangle.verts]⟩
  have hq := (mem_vertexLinkStarTriangles_iff K s.d s.e q).2
    ⟨(mem_vertexLinkTriangles_iff K s.d q).2 ⟨s.targetTet₁,hm1,h1⟩,
      by simp [q,LinkTriangle.verts]⟩
  have hr := (mem_vertexLinkStarTriangles_iff K s.d s.e r).2
    ⟨(mem_vertexLinkTriangles_iff K s.d r).2 ⟨s.targetTet₂,hm2,h2⟩,
      by simp [r,LinkTriangle.verts]⟩
  have hrep : VertexLinkVertexRepresented K s.d s.e :=
    ⟨p, ((mem_vertexLinkStarTriangles_iff K s.d s.e p).1 hp).1,
      ((mem_vertexLinkStarTriangles_iff K s.d s.e p).1 hp).2⟩
  have hpq : p ≠ q := by
    intro h
    exact hbc (congrArg LinkTriangle.v1 h)
  have hpr : p ≠ r := by
    intro h
    exact hab (congrArg LinkTriangle.v0 h)
  have hqr : q ≠ r := by
    intro h
    exact hab (congrArg LinkTriangle.v0 h)
  have hpqA : VertexLinkStarAdjacent K s.d s.e p q :=
    ⟨hp,hq,s.a,hae,by simp [p,LinkTriangle.verts],by simp [q,LinkTriangle.verts]⟩
  have hprA : VertexLinkStarAdjacent K s.d s.e p r :=
    ⟨hp,hr,s.b,hbe,by simp [p,LinkTriangle.verts],by simp [r,LinkTriangle.verts]⟩
  have hqrA : VertexLinkStarAdjacent K s.d s.e q r :=
    ⟨hq,hr,s.c,hce,by simp [q,LinkTriangle.verts],by simp [r,LinkTriangle.verts]⟩
  have hall := g3_triangle_star_exhaustion
    (vertexLinkStarConnected_of_topologicalThreeManifold K hcore hM hrep)
    (hcore.vertexLinkStarDegreeTwo hrep)
    hp hq hr hpq hpr hqr hpqA hprA hqrA
  intro t ht he
  have htK : t ∈ K.tets := by simp [K,ht]
  obtain ⟨w, hw, htw⟩ :=
    exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K s.d t htK he.1
  have hwStar := (mem_vertexLinkStarTriangles_iff K s.d s.e w).2
    ⟨hw, (t.mem_linkTriangleAt?_iff s.d s.e w htw hed).2 he.2⟩
  have hn0 := (List.pairwise_cons.mp hcore.2.1).1
  have hn1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hcore.2.1).2).1
  have hn2 := (List.pairwise_cons.mp
    (List.pairwise_cons.mp (List.pairwise_cons.mp hcore.2.1).2).2).1
  rcases hall w hwStar with hw0 | hw1 | hw2
  · exact hn0 t (by simp [ht])
      (sameTetVertices_symm (g3_same_of_equal_link_extract (hw0 ▸ htw) h0))
  · exact hn1 t (by simp [ht])
      (sameTetVertices_symm (g3_same_of_equal_link_extract (hw1 ▸ htw) h1))
  · exact hn2 t ht
      (sameTetVertices_symm (g3_same_of_equal_link_extract (hw2 ▸ htw) h2))

/-- The four canonical sources exhaust the absorbed vertex star in a
genuine closed 3-manifold. Reuse the established connected-link theorem. -/
theorem g3_three_face_star_saturated
    (s : Move41Site) (rest : List Tet)
    (hcore : ClosedTriangulationCore (s.headStellar rest))
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold
      (s.headStellar rest)) :
    ∀ t ∈ rest, s.e ∉ t.verts := by
  let K := s.headStellar rest
  have hm0 : s.sourceTet₀ ∈ K.tets := by simp [K,Move41Site.headStellar]
  have hm1 : s.sourceTet₁ ∈ K.tets := by simp [K,Move41Site.headStellar]
  have hm2 : s.sourceTet₂ ∈ K.tets := by simp [K,Move41Site.headStellar]
  have hm3 : s.sourceTet₃ ∈ K.tets := by simp [K,Move41Site.headStellar]
  have he : s.e ∈ vertexSupport K := (mem_vertexSupport_iff K s.e).2
    (List.mem_flatMap.mpr ⟨s.sourceTet₀,hm0,by simp [Move41Site.sourceTet₀,Tet.verts]⟩)
  have hnd : s.sourceTets.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact s.sourceDistinct.imp (fun {x y} hxy heq => by
      subst y
      exact hxy (fun _ => Iff.rfl))
  have hsat := s.represented_sourceCluster_saturates_center_of_connectedLink
    hcore hm0 (sameTetVertices_refl _) hm1 (sameTetVertices_refl _)
    hm2 (sameTetVertices_refl _) hm3 (sameTetVertices_refl _) hnd
    (vertexLinkConnected_of_topologicalThreeManifold K hcore hM he)
  have hpair : (s.sourceTets ++ rest).Pairwise
      (fun t u => ¬ SameTetVertices t u) := hcore.2.1
  intro t ht heT
  have htK : t ∈ K.tets := by
    change t ∈ s.sourceTets ++ rest
    exact List.mem_append_right s.sourceTets ht
  obtain ⟨u, hu, htu⟩ := hsat t htK heT
  exact (List.pairwise_append.mp hpair).2.2 u hu t ht
    (sameTetVertices_symm htu)

/-- Forward interface suffices for the two-face attachment in an honest
manifold; the absorbed edge guard is now a derived theorem. -/
theorem g3_shell_two_faces_of_forward_patch
    (s : Move32Site) (U : List Tet) (P : List LinkTriangle)
    (hd : [s.a,s.b,s.c,s.d,s.e].Nodup)
    (hcore : ClosedTriangulationCore
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: (U ++ g3ConeTets s.a P)})
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: (U ++ g3ConeTets s.a P)})
    (hfresh : ∀ t ∈ U, s.a ∉ t.verts)
    (hbefore : G3BoundaryPatch s.targetTet₂ P [⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩]) :
    CertifiedPachnerStep
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: (U ++ g3ConeTets s.a P)}
      {tets := s.sourceTet₀ :: s.sourceTet₁ :: (U ++ g3ConeTets s.a P)} := by
  have haf : s.a ∉ [s.b,s.c,s.d,s.e] := (List.nodup_cons.mp hd).1
  have hmissingOld : ¬ G3FaceInBoundary [s.b,s.c]
      [⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩] := by
    rintro ⟨q, hq, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hc := hm s.c (by simp)
      simp [LinkTriangle.verts] at hc
      simp at hd
      aesop
    · have hb := hm s.b (by simp)
      simp [LinkTriangle.verts] at hb
      simp at hd
      aesop
  have hn := g3_shell_new_cone_face_absent s.targetTet₂ U P
    [⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩] s.a [s.b,s.c] hfresh
    (fun h => haf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto))
    (by simp [Move32Site.targetTet₂, Tet.verts] <;> aesop)
    hbefore hmissingOld
  apply g3_shell_two_faces s _ hd hcore
  · exact g3_two_face_star_saturated s _ hd hcore hM
  · intro t ht hp
    apply hn
    exact ⟨t, ht, by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2⟩

/-- Forward interface suffices for the three-face attachment in an honest
manifold; the absorbed vertex guard is now a derived theorem. -/
theorem g3_shell_three_faces_of_forward_patch
    (s : Move41Site) (U : List Tet) (P : List LinkTriangle)
    (hcore : ClosedTriangulationCore (s.headStellar (U ++ g3ConeTets s.a P)))
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold
      (s.headStellar (U ++ g3ConeTets s.a P)))
    (hfresh : ∀ t ∈ U, s.a ∉ t.verts)
    (hbefore : G3BoundaryPatch s.sourceTet₃ P
      [⟨s.b,s.c,s.e⟩,⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩]) :
    CertifiedPachnerStep (s.headStellar (U ++ g3ConeTets s.a P))
      {tets := s.targetTet :: (U ++ g3ConeTets s.a P)} := by
  have hd := s.distinct
  have haf := (List.nodup_cons.mp hd).1
  have hmissingOld : ¬ G3FaceInBoundary [s.b,s.c,s.d]
      [⟨s.b,s.c,s.e⟩,⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩] := by
    rintro ⟨q, hq, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have hv := hm s.d (by simp)
      simp [LinkTriangle.verts] at hv
      simp at hd
      aesop
    · have hv := hm s.c (by simp)
      simp [LinkTriangle.verts] at hv
      simp at hd
      aesop
    · have hv := hm s.b (by simp)
      simp [LinkTriangle.verts] at hv
      simp at hd
      aesop
  have hn := g3_shell_new_cone_face_absent s.sourceTet₃ U P
    [⟨s.b,s.c,s.e⟩,⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩] s.a [s.b,s.c,s.d]
    hfresh (fun h => haf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto))
    (by simp [Move41Site.sourceTet₃, Tet.verts] <;> aesop)
    hbefore hmissingOld
  apply g3_shell_three_faces s _ hcore
  · exact g3_three_face_star_saturated s _ hcore hM
  · intro t ht hs
    apply hn
    exact ⟨t, ht, by
      intro v hv
      apply (hs v).2
      exact hv⟩

/-- The genuine manifold condition needed by the forward attachment
templates propagates through the existing certified shell sweep. -/
theorem G3ShellSweep.honestManifold {K L : Triangulation}
    (h : G3ShellSweep K L)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K) :
    TriangulationRealizationIsClosedConnectedTopologicalThreeManifold L := by
  obtain ⟨e⟩ := h.homeomorphic
  exact triangulationRealizationIsClosedConnectedTopologicalThreeManifold_of_homeomorph e hM

end Poincare

#print axioms Poincare.g3_triangle_star_exhaustion
#print axioms Poincare.g3_two_face_star_saturated
#print axioms Poincare.g3_three_face_star_saturated
#print axioms Poincare.g3_shell_two_faces_of_forward_patch
#print axioms Poincare.g3_shell_three_faces_of_forward_patch
#print axioms Poincare.G3ShellSweep.honestManifold
