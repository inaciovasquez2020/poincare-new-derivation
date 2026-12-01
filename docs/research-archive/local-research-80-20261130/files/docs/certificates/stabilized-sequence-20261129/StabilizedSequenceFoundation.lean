import Poincare.MoveSupportObstruction
import Poincare.Move41TopologyPreservingDescent
import Poincare.Move32TopologyPreservingDescent
import Poincare.Move23SimpleBistellarData

namespace Poincare.StabilizedSequence

/-- Legal stabilized paths using actual repository
    bistellar replacements. The inverse 4-1 constructor
    represents a certified inverse step, not yet an
    existence theorem for fresh stellar insertion. -/
inductive LegalPath :
    Triangulation → Triangulation → Prop
  | refl (K : Triangulation) :
      LegalPath K K

  | move23 {K L : Triangulation}
      (path : LegalPath K L)
      (core : ClosedTriangulationCore L)
      (s : Move23Site)
      (legal : s.LegalIn L) :
      LegalPath K (s.replace L)

  | move32 {K L : Triangulation}
      (path : LegalPath K L)
      (core : ClosedTriangulationCore L)
      (s : Move32Site)
      (legal : s.LegalIn L) :
      LegalPath K (s.replace L)

  | move41 {K L : Triangulation}
      (path : LegalPath K L)
      (core : ClosedTriangulationCore L)
      (s : Move41Site)
      (legal : s.LegalIn L) :
      LegalPath K (s.replace L)

  | move14 {K L M : Triangulation}
      (path : LegalPath K L)
      (core : ClosedTriangulationCore M)
      (s : Move41Site)
      (legal : s.LegalIn M)
      (inverse : s.replace M = L) :
      LegalPath K M

theorem preserves_closedCore
    {K L : Triangulation}
    (path : LegalPath K L)
    (core : ClosedTriangulationCore K) :
    ClosedTriangulationCore L := by
  induction path with
  | refl => exact core
  | move23 _ hc s hl _ =>
      exact hc.move23Site_replace_closedCore s hl
  | move32 _ hc s hl _ =>
      exact hc.move32Site_replace_closedCore s hl
  | move41 _ hc s hl _ =>
      exact hc.move41Site_replace_closedCore s hl
  | move14 _ hc _ _ _ _ =>
      exact hc

theorem trans
    {K L M : Triangulation}
    (hKL : LegalPath K L)
    (hLM : LegalPath L M) :
    LegalPath K M := by
  induction hLM with
  | refl => exact hKL
  | move23 _ hc s hl ih =>
      exact LegalPath.move23 ih hc s hl
  | move32 _ hc s hl ih =>
      exact LegalPath.move32 ih hc s hl
  | move41 _ hc s hl ih =>
      exact LegalPath.move41 ih hc s hl
  | move14 _ hc s hl heq ih =>
      exact LegalPath.move14 ih hc s hl heq

theorem of_move23_move32_sequence
    {K L : Triangulation}
    (path : LegalMove23Move32Sequence K L) :
    LegalPath K L := by
  induction path with
  | refl => exact LegalPath.refl _
  | move23 _ hc s hl ih =>
      exact LegalPath.move23 ih hc s hl
  | move32 _ hc s hl ih =>
      exact LegalPath.move32 ih hc s hl

theorem preserves_carrier
    {K L : Triangulation}
    (path : LegalPath K L) :
    Nonempty
      (triangulationTopologicalGeometricCarrier K ≃ₜ
        triangulationTopologicalGeometricCarrier L) := by
  induction path with
  | refl =>
      exact ⟨Homeomorph.refl _⟩
  | move23 _ hc s hl ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans
        (hc.move23GeometricCarrierHomeomorph s hl)⟩
  | move32 _ hc s hl ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans
        (hc.move32GeometricCarrierHomeomorph s hl)⟩
  | move41 _ hc s hl ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans
        (hc.move41GeometricCarrierHomeomorph s hl)⟩
  | move14 _ hc s hl heq ih =>
      obtain ⟨e⟩ := ih
      have h :=
        (hc.move41GeometricCarrierHomeomorph s hl).symm
      rw [heq] at h
      exact ⟨e.trans h⟩

/-- A profitable certified stabilized sequence gives
    an actual topology-preserving descent witness. -/
theorem strict_descent_certificate
    {K L : Triangulation}
    (core : ClosedTriangulationCore K)
    (path : LegalPath K L)
    (profit : PhiSupport L < PhiSupport K) :
    ClosedTriangulationCore L ∧
      PhiSupport L < PhiSupport K ∧
      Nonempty
        (triangulationTopologicalGeometricCarrier K ≃ₜ
          triangulationTopologicalGeometricCarrier L) := by
  exact ⟨preserves_closedCore path core,
    profit, preserves_carrier path⟩

/-- Preparation and reduction can be composed without
    introducing additional topological hypotheses. -/
theorem prepared_descent
    {K L M : Triangulation}
    (core : ClosedTriangulationCore K)
    (prepare : LegalPath K L)
    (reduce : LegalPath L M)
    (profit : PhiSupport M < PhiSupport K) :
    ClosedTriangulationCore M ∧
      PhiSupport M < PhiSupport K ∧
      Nonempty
        (triangulationTopologicalGeometricCarrier K ≃ₜ
          triangulationTopologicalGeometricCarrier M) := by
  exact strict_descent_certificate core
    (trans prepare reduce) profit

end Poincare.StabilizedSequence

#print axioms Poincare.StabilizedSequence.preserves_closedCore
#print axioms Poincare.StabilizedSequence.trans
#print axioms Poincare.StabilizedSequence.of_move23_move32_sequence
#print axioms Poincare.StabilizedSequence.preserves_carrier
#print axioms Poincare.StabilizedSequence.strict_descent_certificate
#print axioms Poincare.StabilizedSequence.prepared_descent
