import Poincare.U16ExactBarrier.U16EdgeFoundation

namespace Poincare.U16ExactBarrier

def CompleteOneSkeleton (K : Triangulation) : Prop :=
  ∀ a b : Nat,
    a ∈ vertexSupport K →
    b ∈ vertexSupport K →
    a ≠ b →
    ∃ t ∈ K.tets, a ∈ t.verts ∧ b ∈ t.verts

theorem completeSkeleton_excludes_move23
    {K : Triangulation}
    (hc : CompleteOneSkeleton K)
    (s : Move23Site) :
    ¬ s.LegalIn K := by
  intro hs
  obtain ⟨⟨t, ht, hts⟩, ⟨u, hu, hus⟩⟩ := hs.1
  have hd : s.d ∈ vertexSupport K := by
    rw [mem_vertexSupport_iff]
    exact List.mem_flatMap.mpr
      ⟨t, ht, (hts s.d).2
        (by simp [Move23Site.leftTet, Tet.verts])⟩
  have he : s.e ∈ vertexSupport K := by
    rw [mem_vertexSupport_iff]
    exact List.mem_flatMap.mpr
      ⟨u, hu, (hus s.e).2
        (by simp [Move23Site.rightTet, Tet.verts])⟩
  have hde : s.d ≠ s.e := by
    have h := s.distinct
    simp at h
    aesop
  obtain ⟨v, hv, hvd, hve⟩ :=
    hc s.d s.e hd he hde
  exact hs.2.2 v hv ⟨hvd, hve⟩

#print axioms completeSkeleton_excludes_move23

end Poincare.U16ExactBarrier
