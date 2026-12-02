import Poincare.NativeDualProfitLocal
import Poincare.GlobalPhiSupportDegreeGap
import Mathlib.Tactic

namespace Poincare.NativeResidual

open ResidualClosureBridge

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

/-- Exact native defect cost of a legal 2-to-3 move
    on a closed core. The reverse saves four. -/
theorem native_move23_exact_defect
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K) :
    PhiSupport (s.replace K) =
      PhiSupport K + 4 := by

  have hdNew :
      s.d ∈ vertexSupport (s.replace K) := by
    rw [mem_vertexSupport_iff]
    simp only [allVerts,List.mem_flatMap]
    refine ⟨s.newTet₀,?_,?_⟩
    · rw [s.replace_tets_eq K]
      simp
    · simp [Move23Site.newTet₀,Tet.verts]

  have heNew :
      s.e ∈ vertexSupport (s.replace K) := by
    rw [mem_vertexSupport_iff]
    simp only [allVerts,List.mem_flatMap]
    refine ⟨s.newTet₀,?_,?_⟩
    · rw [s.replace_tets_eq K]
      simp
    · simp [Move23Site.newTet₀,Tet.verts]

  have hdOld :
      s.d ∈ vertexSupport K :=
    (s.replace_vertexSupport_mem_iff K hl s.d).mp
      hdNew

  have heOld :
      s.e ∈ vertexSupport K :=
    (s.replace_vertexSupport_mem_iff K hl s.e).mp
      heNew

  have hminD :=
    hc.vertexDegree_ge_four_of_mem_vertexSupport
      hdOld

  have hminE :=
    hc.vertexDegree_ge_four_of_mem_vertexSupport
      heOld

  have hdegrees :=
    s.replace_vertexDegree_site K hl

  have hbalance :=
    s.replace_PhiSupport_balance K hl

  have defect_eq (v : Nat)
      (hv : 4 ≤ vertexDegree K v)
      (hinc :
        vertexDegree (s.replace K) v =
          vertexDegree K v + 2) :
      vertexDefect (s.replace K) v =
        vertexDefect K v + 2 := by

    unfold vertexDefect targetDegree

    change
      Int.natAbs ((vertexDegree (s.replace K) v : Int) - 4) =
        Int.natAbs ((vertexDegree K v : Int) - 4) + 2

    have hnonnegOld :
        0 ≤ (vertexDegree K v : Int) - 4 := by
      omega

    have hnonnegNew :
        0 ≤ (vertexDegree (s.replace K) v : Int) - 4 := by
      omega

    have hOldAbs :=
      Int.natAbs_of_nonneg hnonnegOld

    have hNewAbs :=
      Int.natAbs_of_nonneg hnonnegNew

    omega

  have hd :=
    defect_eq s.d hminD hdegrees.2.2.2.1

  have he :=
    defect_eq s.e hminE hdegrees.2.2.2.2

  omega

/-- Certified reverse expansion with simultaneous
    strict junction descent, exact defect descent,
    and preservation of the native carrier. -/
theorem native_dual_profit_contraction
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hde : ¬ Resolved (s.replace K) S
      (edge s.d s.e))
    (htwo :
      2 ≤ junctionCount (Resolved (s.replace K) S)
        [s.newTet₀,s.newTet₁,s.newTet₂]) :
    ClosedTriangulationCore (s.replace K) ∧
    Nonempty
      (triangulationTopologicalGeometricCarrier
        (s.replace K) ≃ₜ
        triangulationTopologicalGeometricCarrier K) ∧
    PhiSupport K + 4 =
      PhiSupport (s.replace K) ∧
    junctionCount (Resolved K S) K.tets + 1 ≤
      junctionCount (Resolved (s.replace K) S)
        (s.replace K).tets := by

  exact ⟨
    hc.move23Site_replace_closedCore s hl,
    ⟨(hc.move23GeometricCarrierHomeomorph s hl).symm⟩,
    (native_move23_exact_defect hc s hl).symm,
    strict_native_contraction_junction
      hc s hl S hde htwo
  ⟩

end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.native_move23_exact_defect
#print axioms Poincare.NativeResidual.native_dual_profit_contraction
