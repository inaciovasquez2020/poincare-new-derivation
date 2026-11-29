/-!
Append after G2ReentryIntegrationCandidate.lean. The actual nonself
complementary-edge exclusion collapses the source-face classification.
This does not exclude generic high-incidence edges or prove global descent.
-/
namespace Poincare

theorem g2_sourceFace_forces_legal_move23
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (hNoFour : ∀ v ∈ vertexSupport K, vertexDegree K v ≠ 4)
    (s : Move32Site)
    (hs : s.RealizedIn K)
    (hobstruction : ∃ τ ∈ K.tets,
      s.a ∈ τ.verts ∧ s.b ∈ τ.verts ∧ s.c ∈ τ.verts) :
    ∃ m : Move23Site,
      m.a = s.a ∧ m.b = s.b ∧ m.c = s.c ∧ m.LegalIn K := by
  have hlinks : ∀ v ∈ vertexSupport K, VertexLinkConnected K v := by
    intro v hv
    exact vertexLinkConnected_of_topologicalThreeManifold K hcore hM hv
  have hconn : TetrahedronVertexOverlapConnected K :=
    hcore.tetrahedronVertexOverlapConnected_of_topologicalThreeManifold hM
  rcases
    hcore.exists_legal_move23_or_nonself_complementEdge_of_move32_sourceFace_obstruction
      hlinks hconn hNoFour s hs hobstruction
    with hmove | hedge
  · exact hmove
  · rcases hedge with
      ⟨τ, ρ, x, y, σ, hτ, hρ, hne,
        haτ, hbτ, hcτ, haρ, hbρ, hcρ, hxτ, hxABC,
        hyρ, hyABC, hxy, hσ, hxσ, hyσ, hnonself⟩
    exact False.elim
      (g2_no_nonself_complement_edge_candidate
        hcore hM hSC s hs hτ hρ hne
        haτ hbτ hcτ haρ hbρ hcρ hxτ hxABC hyρ hyABC hxy
        hσ hxσ hyσ hnonself)

theorem g2_incidence_three_descent_or_legal_move23
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (hNoFour : ∀ v ∈ vertexSupport K, vertexDegree K v ≠ 4)
    (d e : Nat)
    (hde : d ≠ e)
    (hthree : (K.tets.filter
      (fun τ => decide (d ∈ τ.verts ∧ e ∈ τ.verts))).length = 3) :
    (∃ L : Triangulation,
      ClosedTriangulationCore L ∧ PhiSupport L < PhiSupport K ∧
      Nonempty (triangulationTopologicalGeometricCarrier K ≃ₜ
        triangulationTopologicalGeometricCarrier L)) ∨
    (∃ m : Move23Site, m.LegalIn K) := by
  rcases
    hcore.exists_descent_or_realized_sourceFace_obstruction_of_edgeIncidence_three
      hNoFour d e hde hthree
    with hdescent | hobstruction
  · exact Or.inl hdescent
  · obtain ⟨s, _, _, hs, _, hface⟩ := hobstruction
    obtain ⟨m, _, _, _, hm⟩ :=
      g2_sourceFace_forces_legal_move23 hcore hM hSC hNoFour s hs hface
    exact Or.inr ⟨m, hm⟩

#print axioms g2_sourceFace_forces_legal_move23
#print axioms g2_incidence_three_descent_or_legal_move23

end Poincare
