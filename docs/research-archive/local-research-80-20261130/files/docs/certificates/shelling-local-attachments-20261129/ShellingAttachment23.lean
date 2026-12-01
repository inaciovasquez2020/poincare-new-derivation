import Poincare.Move23SimpleBistellarData
import Mathlib.Tactic

namespace Poincare

/-- In a closed triangulation, two represented
    tetrahedra with an absent opposite edge
    determine a legal 2-to-3 move. -/
theorem shelling_move23_legal_of_realized
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move23Site)
    (hrealized : s.RealizedIn K)
    (habsent : s.NewEdgeAbsent K) :
    s.LegalIn K := by
  refine ⟨hrealized, ?_, habsent⟩

  have hnd : [s.a, s.b, s.c].Nodup := by
    have h := s.distinct
    simp at h ⊢
    aesop

  obtain ⟨τ, hτ, hs⟩ := hrealized.1

  change
    (K.tets.filter
      (fun ρ =>
        s.a ∈ ρ.verts ∧
        s.b ∈ ρ.verts ∧
        s.c ∈ ρ.verts)).length = 2

  exact hcore.2.2 s.a s.b s.c hnd
    ⟨τ, hτ,
      (hs s.a).2
        (by simp [Move23Site.leftTet, Tet.verts]),
      (hs s.b).2
        (by simp [Move23Site.leftTet, Tet.verts]),
      (hs s.c).2
        (by simp [Move23Site.leftTet, Tet.verts])⟩

end Poincare

#print axioms Poincare.shelling_move23_legal_of_realized
