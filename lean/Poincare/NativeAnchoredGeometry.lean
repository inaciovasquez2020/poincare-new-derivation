import Poincare.NativeExactClosure
import Poincare.Move41CombinatorialFoundation
import Mathlib.Tactic

namespace Poincare.NativeResidual

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

def anchorMap (s : Move41Site) (v : Nat) : Nat :=
  if v = s.e then s.a else v

private theorem source_face
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    (t : Tet)
    (ht : t ∈ s.sourceTets)
    {x y z : Nat}
    (hx : x ∈ t.verts)
    (hy : y ∈ t.verts)
    (hz : z ∈ t.verts) :
    FaceIn K.tets x y z := by
  have hlen := hl.sourceOccursExactlyOnce t ht
  have hne :
      K.tets.filter
        (fun r => sameTetVerticesBool r t) ≠ [] := by
    intro hempty
    simp [hempty] at hlen
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hne
  have hr' :
      r ∈ K.tets ∧ SameTetVertices r t := by
    simpa [sameTetVerticesBool_eq_true_iff] using hr
  exact ⟨r,hr'.1,
    (hr'.2 x).mpr hx,
    (hr'.2 y).mpr hy,
    (hr'.2 z).mpr hz⟩

private theorem face_of_same
    {L : List Tet}
    {x y z a b c : Nat}
    (h : SameTripleVertices x y z a b c)
    (hf : FaceIn L a b c) :
    FaceIn L x y z := by
  obtain ⟨t,ht,ha,hb,hc⟩ := hf
  have aux (v : Nat)
      (hv : v = x ∨ v = y ∨ v = z) :
      v ∈ t.verts := by
    rcases (h v).mp hv with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  exact ⟨t,ht,
    aux x (Or.inl rfl),
    aux y (Or.inr (Or.inl rfl)),
    aux z (Or.inr (Or.inr rfl))⟩

private theorem unchanged_mem_original
    {K : Triangulation}
    {s : Move41Site}
    {t : Tet}
    (ht : t ∈ s.unchangedTets K) :
    t ∈ K.tets :=
  mem_of_mem_eraseFirstSameTet
    (mem_of_mem_eraseFirstSameTet
      (mem_of_mem_eraseFirstSameTet
        (mem_of_mem_eraseFirstSameTet ht)))

private theorem unchanged_of_no_center
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    {t : Tet}
    (ht : t ∈ K.tets)
    (he : s.e ∉ t.verts) :
    t ∈ s.unchangedTets K := by
  have hn (r : Tet) (hr : r ∈ s.sourceTets) :
      ¬ SameTetVertices t r := by
    intro hh
    exact he
      ((Move41Site.mem_source_iff_of_center_mem
        hl ht).mpr ⟨r,hr,hh⟩)

  have h0 := mem_eraseFirstSameTet_of_mem_of_not_same
    ht (hn s.sourceTet₀ (by simp [Move41Site.sourceTets]))

  have h1 := mem_eraseFirstSameTet_of_mem_of_not_same
    h0 (hn s.sourceTet₁ (by simp [Move41Site.sourceTets]))

  have h2 := mem_eraseFirstSameTet_of_mem_of_not_same
    h1 (hn s.sourceTet₂ (by simp [Move41Site.sourceTets]))

  exact mem_eraseFirstSameTet_of_mem_of_not_same
    h2 (hn s.sourceTet₃ (by simp [Move41Site.sourceTets]))

/-- Every old nondegenerate face survives the inverse
    4-to-1 insertion. -/
theorem anchored_old_faces_preserved
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    {x y z : Nat}
    (hn : [x,y,z].Nodup)
    (hf : FaceIn (s.replace K).tets x y z) :
    FaceIn K.tets x y z := by
  obtain ⟨t,ht,hx,hy,hz⟩ := hf
  change t ∈ s.targetTet :: s.unchangedTets K at ht
  rcases List.mem_cons.mp ht with rfl | ht
  · rcases Tet.distinct_triple_face_cases
      s.targetTet x y z hn hx hy hz
      with h | h | h | h
    · apply face_of_same
        (a := s.b) (b := s.c) (c := s.d)
        (by simpa [Move41Site.targetTet] using h)
      exact source_face hl s.sourceTet₃
        (by simp [Move41Site.sourceTets])
        (by simp [Move41Site.sourceTet₃, Tet.verts])
        (by simp [Move41Site.sourceTet₃, Tet.verts])
        (by simp [Move41Site.sourceTet₃, Tet.verts])
    · apply face_of_same
        (a := s.a) (b := s.c) (c := s.d)
        (by simpa [Move41Site.targetTet] using h)
      exact source_face hl s.sourceTet₂
        (by simp [Move41Site.sourceTets])
        (by simp [Move41Site.sourceTet₂, Tet.verts])
        (by simp [Move41Site.sourceTet₂, Tet.verts])
        (by simp [Move41Site.sourceTet₂, Tet.verts])
    · apply face_of_same
        (a := s.a) (b := s.b) (c := s.d)
        (by simpa [Move41Site.targetTet] using h)
      exact source_face hl s.sourceTet₁
        (by simp [Move41Site.sourceTets])
        (by simp [Move41Site.sourceTet₁, Tet.verts])
        (by simp [Move41Site.sourceTet₁, Tet.verts])
        (by simp [Move41Site.sourceTet₁, Tet.verts])
    · apply face_of_same
        (a := s.a) (b := s.b) (c := s.c)
        (by simpa [Move41Site.targetTet] using h)
      exact source_face hl s.sourceTet₀
        (by simp [Move41Site.sourceTets])
        (by simp [Move41Site.sourceTet₀, Tet.verts])
        (by simp [Move41Site.sourceTet₀, Tet.verts])
        (by simp [Move41Site.sourceTet₀, Tet.verts])
  · exact ⟨t,unchanged_mem_original ht,hx,hy,hz⟩

/-- Collapsing the inserted center to its anchor sends
    every fine face into an old represented tetrahedron.
    Degenerate image triples are deliberately allowed. -/
theorem anchored_face_projection
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    {x y z : Nat}
    (hf : FaceIn K.tets x y z) :
    FaceIn (s.replace K).tets
      (anchorMap s x)
      (anchorMap s y)
      (anchorMap s z) := by

  obtain ⟨t,ht,hx,hy,hz⟩ := hf

  by_cases he : s.e ∈ t.verts
  · obtain ⟨r,hr,hsame⟩ :=
      hl.centerSaturated t ht he

    have hm (v : Nat) (hv : v ∈ t.verts) :
        anchorMap s v ∈ s.targetTet.verts := by
      by_cases hve : v = s.e
      · simp [anchorMap, hve,
          Move41Site.targetTet, Tet.verts]
      · have hv' := (hsame v).mp hv
        simp only [anchorMap, if_neg hve]
        simp [Move41Site.sourceTets] at hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          simp [Move41Site.sourceTet₀,
            Move41Site.sourceTet₁,
            Move41Site.sourceTet₂,
            Move41Site.sourceTet₃,
            Move41Site.targetTet,
            Tet.verts] at hv' ⊢ <;> aesop

    exact ⟨s.targetTet,
      by simp [Move41Site.replace],
      hm x hx, hm y hy, hm z hz⟩

  · have hu := unchanged_of_no_center hl ht he

    have hm (v : Nat) (hv : v ∈ t.verts) :
        anchorMap s v ∈ t.verts := by
      have hve : v ≠ s.e := by
        intro h
        exact he (h ▸ hv)
      simpa [anchorMap,hve] using hv

    exact ⟨t,by simp [Move41Site.replace,hu],
      hm x hx, hm y hy, hm z hz⟩

/-- Each anchor-to-center-to-spoke triangle is
    genuinely represented in the fine triangulation. -/
theorem anchored_spoke_face
    {K : Triangulation}
    {s : Move41Site}
    (hl : s.LegalIn K)
    (u : Nat)
    (hu : u = s.b ∨ u = s.c ∨ u = s.d) :
    FaceIn K.tets s.a s.e u := by
  rcases hu with rfl | rfl | rfl
  · exact source_face hl s.sourceTet₀
      (by simp [Move41Site.sourceTets])
      (by simp [Move41Site.sourceTet₀,Tet.verts])
      (by simp [Move41Site.sourceTet₀,Tet.verts])
      (by simp [Move41Site.sourceTet₀,Tet.verts])
  · exact source_face hl s.sourceTet₀
      (by simp [Move41Site.sourceTets])
      (by simp [Move41Site.sourceTet₀,Tet.verts])
      (by simp [Move41Site.sourceTet₀,Tet.verts])
      (by simp [Move41Site.sourceTet₀,Tet.verts])
  · exact source_face hl s.sourceTet₁
      (by simp [Move41Site.sourceTets])
      (by simp [Move41Site.sourceTet₁,Tet.verts])
      (by simp [Move41Site.sourceTet₁,Tet.verts])
      (by simp [Move41Site.sourceTet₁,Tet.verts])

end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.anchored_old_faces_preserved
#print axioms Poincare.NativeResidual.anchored_face_projection
#print axioms Poincare.NativeResidual.anchored_spoke_face
