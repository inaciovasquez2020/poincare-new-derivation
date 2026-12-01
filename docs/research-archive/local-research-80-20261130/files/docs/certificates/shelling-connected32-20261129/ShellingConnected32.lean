import Poincare.GlobalEdgeCyclicFan
import Poincare.GlobalMove32SharedEdgeThreeTetSaturation
import Poincare.Move32TopologyPreservingDescent
import Mathlib.Tactic

namespace Poincare

/-- Exact ambient saturation of a realized three-tetrahedron
    edge star supplies genuine Move32 legality, provided
    the opposite triangle is absent. -/
theorem shelling_move32_legal_of_saturated_star
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move32Site)
    (hrealized : s.RealizedIn K)
    (hsaturated :
      ∀ τ ∈ K.tets,
        s.d ∈ τ.verts →
        s.e ∈ τ.verts →
        SameTetVertices τ s.targetTet₀ ∨
        SameTetVertices τ s.targetTet₁ ∨
        SameTetVertices τ s.targetTet₂)
    (habsent : s.SourceFaceAbsent K) :
    s.LegalIn K := by
  classical

  have hfive :=
    hcore.move32Site_distinct s hrealized

  refine ⟨hrealized, ?_, habsent⟩

  rcases hrealized with
    ⟨⟨t0, ht0, hs0⟩,
      ⟨t1, ht1, hs1⟩,
      ⟨t2, ht2, hs2⟩⟩

  let edgeTets :=
    K.tets.filter
      (fun τ =>
        s.d ∈ τ.verts ∧ s.e ∈ τ.verts)

  have h01 : t0 ≠ t1 := by
    intro h
    subst t1
    exact s.targetTet₀_not_same_targetTet₁
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs0) hs1)

  have h02 : t0 ≠ t2 := by
    intro h
    subst t2
    exact s.targetTet₀_not_same_targetTet₂
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs0) hs2)

  have h12 : t1 ≠ t2 := by
    intro h
    subst t2
    exact s.targetTet₁_not_same_targetTet₂
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs1) hs2)

  have hm0 : t0 ∈ edgeTets := by
    simp only [edgeTets, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨ht0,
      (hs0 s.d).2
        (by simp [Move32Site.targetTet₀, Tet.verts]),
      (hs0 s.e).2
        (by simp [Move32Site.targetTet₀, Tet.verts])⟩

  have hm1 : t1 ∈ edgeTets := by
    simp only [edgeTets, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨ht1,
      (hs1 s.d).2
        (by simp [Move32Site.targetTet₁, Tet.verts]),
      (hs1 s.e).2
        (by simp [Move32Site.targetTet₁, Tet.verts])⟩

  have hm2 : t2 ∈ edgeTets := by
    simp only [edgeTets, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨ht2,
      (hs2 s.d).2
        (by simp [Move32Site.targetTet₂, Tet.verts]),
      (hs2 s.e).2
        (by simp [Move32Site.targetTet₂, Tet.verts])⟩

  have hnK : K.tets.Nodup := by
    exact hcore.2.1.imp
      (fun hnot heq =>
        hnot (by
          subst heq
          exact sameTetVertices_refl _))

  have hn : edgeTets.Nodup := by
    dsimp [edgeTets]
    apply List.Nodup.filter
    exact hnK

  have hset :
      edgeTets.toFinset =
        ({t0, t1, t2} : Finset Tet) := by
    ext τ
    simp only [List.mem_toFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hτ
      have hdata :
          τ ∈ K.tets ∧
          s.d ∈ τ.verts ∧
          s.e ∈ τ.verts := by
        simpa only [edgeTets, List.mem_filter,
          decide_eq_true_eq] using hτ
      rcases hsaturated τ hdata.1
        hdata.2.1 hdata.2.2 with h | h | h
      · exact Or.inl
          (hcore.eq_of_mem_of_sameTetVertices
            hdata.1 ht0
            (sameTetVertices_trans h
              (sameTetVertices_symm hs0)))
      · exact Or.inr (Or.inl
          (hcore.eq_of_mem_of_sameTetVertices
            hdata.1 ht1
            (sameTetVertices_trans h
              (sameTetVertices_symm hs1))))
      · exact Or.inr (Or.inr
          (hcore.eq_of_mem_of_sameTetVertices
            hdata.1 ht2
            (sameTetVertices_trans h
              (sameTetVertices_symm hs2))))
    · rintro (rfl | rfl | rfl)
      · exact hm0
      · exact hm1
      · exact hm2

  change edgeTets.length = 3
  calc
    edgeTets.length = edgeTets.toFinset.card :=
      (List.toFinset_card_of_nodup hn).symm
    _ = 3 := by
      rw [hset]
      simp [h01, h02, h12]

end Poincare

#print axioms Poincare.shelling_move32_legal_of_saturated_star

namespace Poincare

/-- A realized triangular edge fan in a closed topological
    three-manifold exhausts its ambient edge star.
    Consequently, opposite-face absence suffices for
    genuine 3-to-2 legality. -/
theorem shelling_move32_legal_of_manifold
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (hM :
      TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (s : Move32Site)
    (hrealized : s.RealizedIn K)
    (habsent : s.SourceFaceAbsent K) :
    s.LegalIn K := by
  classical

  have hfive :=
    hcore.move32Site_distinct s hrealized

  apply shelling_move32_legal_of_saturated_star
    hcore s hrealized
  swap
  · exact habsent

  rcases hrealized with
    ⟨⟨t0, ht0, hs0⟩,
      ⟨t1, ht1, hs1⟩,
      ⟨t2, ht2, hs2⟩⟩

  have h01 : t0 ≠ t1 := by
    intro h
    subst t1
    exact s.targetTet₀_not_same_targetTet₁
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs0) hs1)

  have h02 : t0 ≠ t2 := by
    intro h
    subst t2
    exact s.targetTet₀_not_same_targetTet₂
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs0) hs2)

  have h12 : t1 ≠ t2 := by
    intro h
    subst t2
    exact s.targetTet₁_not_same_targetTet₂
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs1) hs2)

  have hde : s.d ≠ s.e := by
    simp at hfive
    aesop

  have hd0 : s.d ∈ t0.verts :=
    (hs0 _).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have he0 : s.e ∈ t0.verts :=
    (hs0 _).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have hd1 : s.d ∈ t1.verts :=
    (hs1 _).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have he1 : s.e ∈ t1.verts :=
    (hs1 _).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have hd2 : s.d ∈ t2.verts :=
    (hs2 _).2 (by simp [Move32Site.targetTet₂, Tet.verts])
  have he2 : s.e ∈ t2.verts :=
    (hs2 _).2 (by simp [Move32Site.targetTet₂, Tet.verts])

  have ha0 : s.a ∈ t0.verts :=
    (hs0 _).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have ha1 : s.a ∈ t1.verts :=
    (hs1 _).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have hb0 : s.b ∈ t0.verts :=
    (hs0 _).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have hb2 : s.b ∈ t2.verts :=
    (hs2 _).2 (by simp [Move32Site.targetTet₂, Tet.verts])
  have hc1 : s.c ∈ t1.verts :=
    (hs1 _).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have hc2 : s.c ∈ t2.verts :=
    (hs2 _).2 (by simp [Move32Site.targetTet₂, Tet.verts])

  have closeFace
      (w : Nat)
      (hw : w ≠ s.d)
      (hwe : w ≠ s.e)
      (hlabels : w = s.a ∨ w = s.b ∨ w = s.c)
      {β : Tet}
      (hβ : β ∈ K.tets)
      (hdβ : s.d ∈ β.verts)
      (heβ : s.e ∈ β.verts)
      (hwβ : w ∈ β.verts) :
      β = t0 ∨ β = t1 ∨ β = t2 := by

    have hnd : [s.d, s.e, w].Nodup := by
      simp [hde, hw.symm, hwe.symm]

    rcases hlabels with rfl | rfl | rfl
    · rcases hcore.eq_left_or_eq_right_of_common_face
        hnd ht0 ht1
        ⟨hd0, he0, ha0⟩
        ⟨hd1, he1, ha1⟩
        h01 hβ ⟨hdβ, heβ, hwβ⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hcore.eq_left_or_eq_right_of_common_face
        hnd ht0 ht2
        ⟨hd0, he0, hb0⟩
        ⟨hd2, he2, hb2⟩
        h02 hβ ⟨hdβ, heβ, hwβ⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases hcore.eq_left_or_eq_right_of_common_face
        hnd ht1 ht2
        ⟨hd1, he1, hc1⟩
        ⟨hd2, he2, hc2⟩
        h12 hβ ⟨hdβ, heβ, hwβ⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

  let C : LinkTriangle → Prop :=
    fun σ =>
      ∃ α ∈ K.tets,
        α.linkTriangleAt? s.d = some σ ∧
        (α = t0 ∨ α = t1 ∨ α = t2)

  obtain ⟨σ0, hσ0, hextract0⟩ :=
    exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem
      K s.d t0 ht0 hd0

  have heσ0 : s.e ∈ σ0.verts :=
    (t0.mem_linkTriangleAt?_iff
      s.d s.e σ0 hextract0 hde.symm).2 he0

  have hσ0star : σ0 ∈ vertexLinkStarTriangles K s.d s.e :=
    (mem_vertexLinkStarTriangles_iff
      K s.d s.e σ0).2 ⟨hσ0, heσ0⟩

  have hconnected : VertexLinkStarConnected K s.d s.e :=
    vertexLinkStarConnected_of_topologicalThreeManifold
      K hcore hM ⟨σ0, hσ0, heσ0⟩

  have hC0 : C σ0 :=
    ⟨t0, ht0, hextract0, Or.inl rfl⟩

  have hclosed :
      ∀ {σ ρ},
        VertexLinkStarAdjacent K s.d s.e σ ρ →
        C σ → C ρ := by
    intro σ ρ hadj hCσ

    obtain ⟨α, hα, hExtractα, hcluster⟩ := hCσ

    obtain ⟨hσstar, hρstar, w, hwe, hwσ, hwρ⟩ := hadj

    have hρdata :=
      (mem_vertexLinkStarTriangles_iff
        K s.d s.e ρ).1 hρstar

    obtain ⟨β, hβ, hExtractβ⟩ :=
      (mem_vertexLinkTriangles_iff K s.d ρ).1 hρdata.1

    have hwd : w ≠ s.d := by
      intro hw
      subst w
      exact
        (α.linkTriangleAt?_vertex_not_mem
          s.d σ (hcore.1 α hα) hExtractα) hwσ

    have hwα : w ∈ α.verts :=
      α.linkTriangleAt?_verts_subset
        s.d σ hExtractα w hwσ

    have hwβ : w ∈ β.verts :=
      β.linkTriangleAt?_verts_subset
        s.d ρ hExtractβ w hwρ

    have hdβ : s.d ∈ β.verts := by
      apply (β.linkTriangleAt?_isSome_iff s.d).1
      rw [hExtractβ]
      rfl

    have heβ : s.e ∈ β.verts :=
      β.linkTriangleAt?_verts_subset
        s.d ρ hExtractβ s.e hρdata.2

    have hlabels : w = s.a ∨ w = s.b ∨ w = s.c := by
      rcases hcluster with rfl | rfl | rfl
      · have h := (hs0 w).1 hwα
        simp [Move32Site.targetTet₀, Tet.verts,
          hwd, hwe] at h
        aesop
      · have h := (hs1 w).1 hwα
        simp [Move32Site.targetTet₁, Tet.verts,
          hwd, hwe] at h
        aesop
      · have h := (hs2 w).1 hwα
        simp [Move32Site.targetTet₂, Tet.verts,
          hwd, hwe] at h
        aesop

    exact ⟨β, hβ, hExtractβ,
      closeFace w hwd hwe hlabels hβ hdβ heβ hwβ⟩

  have propagate :
      ∀ {σ ρ : LinkTriangle},
        Relation.ReflTransGen
          (VertexLinkStarAdjacent K s.d s.e) σ ρ →
        C σ → C ρ := by
    intro σ ρ hp
    induction hp with
    | refl => exact id
    | tail _ hadj ih =>
        intro h
        exact hclosed hadj (ih h)

  intro τ hτ hdτ heτ

  obtain ⟨σ, hσ, hExtractτ⟩ :=
    exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem
      K s.d τ hτ hdτ

  have heσ : s.e ∈ σ.verts :=
    (τ.mem_linkTriangleAt?_iff
      s.d s.e σ hExtractτ hde.symm).2 heτ

  have hσstar : σ ∈ vertexLinkStarTriangles K s.d s.e :=
    (mem_vertexLinkStarTriangles_iff
      K s.d s.e σ).2 ⟨hσ, heσ⟩

  have hCσ : C σ :=
    propagate
      (hconnected σ0 hσ0star σ hσstar) hC0

  obtain ⟨β, hβ, hExtractβ, hcluster⟩ := hCσ

  have hτeq :
      ambientTetOfVertexLinkTriangle K s.d ⟨σ, hσ⟩ = τ :=
    hcore.ambientTetOfVertexLinkTriangle_eq
      hσ hτ hExtractτ

  have hβeq :
      ambientTetOfVertexLinkTriangle K s.d ⟨σ, hσ⟩ = β :=
    hcore.ambientTetOfVertexLinkTriangle_eq
      hσ hβ hExtractβ

  have heq : τ = β := hτeq.symm.trans hβeq

  rw [heq]
  rcases hcluster with h | h | h
  · rw [h]
    exact Or.inl hs0
  · rw [h]
    exact Or.inr (Or.inl hs1)
  · rw [h]
    exact Or.inr (Or.inr hs2)

end Poincare

#print axioms Poincare.shelling_move32_legal_of_manifold
