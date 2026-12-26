import Poincare.U16ExactBarrier.U16RootSpecialization
import Poincare.U16ExactBarrier.U16CertifiedStepDelta

namespace Poincare.U16ExactBarrier

theorem initial_excludes_move41
    (s : Move41Site) :
    ¬ s.LegalIn initial := by
  intro hs
  have hc := hs.closedCore.move41Site_center_vertexDegree_eq_four s hs
  have hlen := hs.sourceOccursExactlyOnce
    s.sourceTet₀ (by simp [Move41Site.sourceTets])
  have hn :
      initial.tets.filter
        (fun t => sameTetVerticesBool t s.sourceTet₀) ≠ [] := by
    intro hz
    rw [hz] at hlen
    simp at hlen
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hn
  have hdata :
      t ∈ initial.tets ∧
        SameTetVertices t s.sourceTet₀ := by
    simpa [sameTetVerticesBool_eq_true_iff] using ht
  have he : s.e ∈ vertexSupport initial := by
    rw [mem_vertexSupport_iff]
    exact List.mem_flatMap.mpr
      ⟨t, hdata.1, (hdata.2 s.e).2
        (by simp [Move41Site.sourceTet₀, Tet.verts])⟩
  have hd :=
    List.all_eq_true.mp initial_supported_degrees s.e he
  have h26 : vertexDegree initial s.e = 26 := by
    simpa using hd
  omega

theorem initial_certified_step_defect
    {L : Triangulation}
    (h : CertifiedPachnerStep initial L) :
    PhiSupport L = 360 := by
  have aux (K L : Triangulation)
      (hstep : CertifiedPachnerStep K L) :
      K = initial → PhiSupport L = 360 := by
    cases hstep with
    | move23 hcore s hs =>
        intro heq
        exact (initial_excludes_move23 s
          (heq ▸ hs)).elim
    | move32 hcore s hs =>
        intro heq
        exact (initial_excludes_move32
          (heq ▸ hcore) s (heq ▸ hs)).elim
    | move41 hcore s hs =>
        intro heq
        exact (initial_excludes_move41 s
          (heq ▸ hs)).elim
    | move14 hcore s hs =>
        intro heq
        have hd := certified_move41_delta hcore s hs
        rw [heq, initial_phi] at hd
        omega
  exact aux initial L h rfl

theorem initial_certified_step_barrier
    {L : Triangulation}
    (h : CertifiedPachnerStep initial L) :
    PhiSupport initial + 8 = PhiSupport L := by
  rw [initial_phi, initial_certified_step_defect h]

#print axioms initial_excludes_move41
#print axioms initial_certified_step_defect
#print axioms initial_certified_step_barrier

end Poincare.U16ExactBarrier
