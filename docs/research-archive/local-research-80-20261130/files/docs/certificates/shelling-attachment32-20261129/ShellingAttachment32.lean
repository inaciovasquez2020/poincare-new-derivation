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
