import Poincare.U16ExactBarrier.U16InitialClosedCore

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def finiteSameFacet (t u : Tet) : Bool :=
  (t.verts.all fun v => u.verts.contains v) &&
  (u.verts.all fun v => t.verts.contains v)

theorem finiteSameFacet_iff (t u : Tet) :
    finiteSameFacet t u = true ↔ SameTetVertices t u := by
  simp only [finiteSameFacet, Bool.and_eq_true,
    List.all_eq_true, List.contains_iff_mem,
    SameTetVertices]
  constructor
  · intro h v
    exact ⟨h.1 v, h.2 v⟩
  · intro h
    exact ⟨fun v hv => (h v).1 hv,
      fun v hv => (h v).2 hv⟩

theorem initial_facet_finite_unique :
    initial.tets.Pairwise
      (fun t u => finiteSameFacet t u = false) := by
  decide +kernel

theorem initial_facet_unique :
    initial.tets.Pairwise
      (fun t u => ¬ SameTetVertices t u) := by
  apply initial_facet_finite_unique.imp
  intro t u hfalse hsame
  have htrue := (finiteSameFacet_iff t u).2 hsame
  rw [hfalse] at htrue
  contradiction

#print axioms finiteSameFacet_iff
#print axioms initial_facet_finite_unique
#print axioms initial_facet_unique

end Poincare.U16ExactBarrier
