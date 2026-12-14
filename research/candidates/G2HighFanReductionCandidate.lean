/-!
The existing fail-closed recurrent high-fan theorem specialized to the
simply connected branch, where a source-face obstruction contradicts
the absence of legal Move23. No claim of recurrence exclusion or descent.
Append after G2SourceFaceIntegrationCandidate.lean.
-/
namespace Poincare

theorem g2_exists_recurrent_highFanEdgeCycle
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (hNoFour :
      ∀ v ∈ vertexSupport K,
        vertexDegree K v ≠ 4)
    (hNoMove23 :
      ¬ ∃ m : Move23Site,
        m.LegalIn K)
    (hNoDescent :
      ¬ ∃ K',
        ClosedTriangulationCore K' ∧
        PhiSupport K' < PhiSupport K ∧
        Nonempty
          (triangulationTopologicalGeometricCarrier K ≃ₜ
            triangulationTopologicalGeometricCarrier K'))
    (start : HighFanState K) :
    ∃ states : Nat → HighFanState K,
      states 0 = start ∧
      ∃ i j,
        i + 1 < j ∧
        j ≤ Fintype.card (SupportedEdgeState K) ∧
        (((states i).v = (states j).v ∧
            (states i).x = (states j).x) ∨
          ((states i).v = (states j).x ∧
            (states i).x = (states j).v)) ∧
        (∀ n,
          i ≤ n →
          n < j →
          (states (n + 1)).v = (states n).transition.z0 ∧
          (states (n + 1)).x = (states n).transition.z1) ∧
        ∀ n,
          i ≤ n →
          n < j →
          (states (n + 1)).edgeState ≠
            (states n).edgeState := by
  have hlinks :
      ∀ v ∈ vertexSupport K,
        VertexLinkConnected K v := by
    intro v hv
    exact vertexLinkConnected_of_topologicalThreeManifold K hcore hM hv
  apply
    hcore.exists_finite_recurrent_highFanEdgeCycle_of_noMove23_noDescent_noHigh
      hM hlinks hNoFour hNoMove23 hNoDescent _ start
  intro s hs hface
  obtain ⟨m, _, _, _, hm⟩ :=
    g2_sourceFace_forces_legal_move23 hcore hM hSC hNoFour s hs hface
  exact (hNoMove23 ⟨m, hm⟩).elim

#print axioms g2_exists_recurrent_highFanEdgeCycle

end Poincare
