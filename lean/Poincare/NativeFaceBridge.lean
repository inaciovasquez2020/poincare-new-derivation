import Poincare.Move23UnchangedOverlap
import Poincare.Move23FaceIncidenceTable
import Mathlib.Tactic

namespace Poincare.NativeResidual

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def FaceIn (L : List Tet) (x y z : Nat) : Prop :=
  ∃ t ∈ L,
    x ∈ t.verts ∧ y ∈ t.verts ∧ z ∈ t.verts

private theorem faceIn_iff_pos
    (L : List Tet) (x y z : Nat) :
    FaceIn L x y z ↔
      0 < (L.filter fun t =>
        x ∈ t.verts ∧
        y ∈ t.verts ∧
        z ∈ t.verts).length := by
  rw [List.length_pos_iff_exists_mem]
  unfold FaceIn
  constructor
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, List.mem_filter.mpr
      ⟨ht, by simpa using hp⟩⟩
  · rintro ⟨t, ht⟩
    have hm := List.mem_filter.mp ht
    exact ⟨t, hm.1, by simpa using hm.2⟩

private theorem faceIn_append
    (L M : List Tet) (x y z : Nat) :
    FaceIn (L ++ M) x y z ↔
      FaceIn L x y z ∨ FaceIn M x y z := by
  unfold FaceIn
  simp only [List.mem_append]
  aesop

/-- Exact old patch decomposition, with native
    tetrahedron membership and no assumed face identity. -/
theorem old_patch_faces
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (x y z : Nat) :
    FaceIn K.tets x y z ↔
      FaceIn [s.leftTet, s.rightTet] x y z ∨
      FaceIn (s.unchangedTets K) x y z := by
  let p : Tet → Prop := fun t =>
    x ∈ t.verts ∧ y ∈ t.verts ∧ z ∈ t.verts
  have hinv :
      ∀ t u, SameTetVertices t u →
        (p t ↔ p u) := by
    intro t u h
    change
      (x ∈ t.verts ∧ y ∈ t.verts ∧ z ∈ t.verts) ↔
      (x ∈ u.verts ∧ y ∈ u.verts ∧ z ∈ u.verts)
    rw [h x, h y, h z]
  have hcount :=
    hc.move23Site_unchanged_filter_length_add_local_eq
      s hl p hinv
  rw [faceIn_iff_pos, faceIn_iff_pos, faceIn_iff_pos]
  change
    0 < (K.tets.filter p).length ↔
      0 < ([s.leftTet, s.rightTet].filter p).length ∨
      0 < ((s.unchangedTets K).filter p).length
  omega

/-- Exact new patch decomposition. -/
theorem new_patch_faces
    (K : Triangulation)
    (s : Move23Site)
    (x y z : Nat) :
    FaceIn (s.replace K).tets x y z ↔
      FaceIn [s.newTet₀, s.newTet₁, s.newTet₂]
        x y z ∨
      FaceIn (s.unchangedTets K) x y z := by
  rw [s.replace_tets_eq K]
  change
    FaceIn
      ([s.newTet₀, s.newTet₁, s.newTet₂] ++
        s.unchangedTets K) x y z ↔ _
  exact faceIn_append _ _ _ _ _

def BoundaryFace
    (s : Move23Site) (x y z : Nat) : Prop :=
  SameTripleVertices x y z s.a s.b s.d ∨
  SameTripleVertices x y z s.a s.b s.e ∨
  SameTripleVertices x y z s.a s.c s.d ∨
  SameTripleVertices x y z s.a s.c s.e ∨
  SameTripleVertices x y z s.b s.c s.d ∨
  SameTripleVertices x y z s.b s.c s.e

def NewInternalFace
    (s : Move23Site) (x y z : Nat) : Prop :=
  SameTripleVertices x y z s.a s.d s.e ∨
  SameTripleVertices x y z s.b s.d s.e ∨
  SameTripleVertices x y z s.c s.d s.e

def CommonFace
    (K : Triangulation)
    (s : Move23Site) (x y z : Nat) : Prop :=
  FaceIn (s.unchangedTets K) x y z ∨
  BoundaryFace s x y z

private theorem faceIn_of_same
    {L : List Tet} {t : Tet}
    {x y z a b c : Nat}
    (ht : t ∈ L)
    (h : SameTripleVertices x y z a b c)
    (ha : a ∈ t.verts)
    (hb : b ∈ t.verts)
    (hc : c ∈ t.verts) :
    FaceIn L x y z := by
  have aux (v : Nat)
      (hv : v = x ∨ v = y ∨ v = z) :
      v ∈ t.verts := by
    rcases (h v).mp hv with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  exact ⟨t, ht,
    aux x (Or.inl rfl),
    aux y (Or.inr (Or.inl rfl)),
    aux z (Or.inr (Or.inr rfl))⟩

private theorem old_local_faces
    (s : Move23Site) (x y z : Nat)
    (hn : [x,y,z].Nodup) :
    FaceIn [s.leftTet, s.rightTet] x y z ↔
      BoundaryFace s x y z ∨
      SameTripleVertices x y z s.a s.b s.c := by
  constructor
  · rintro ⟨t, ht, hp⟩
    have h := s.source_local_face_incidence_cases
      x y z hn ht
      ((Tet.containsTriple_eq_true t x y z).2 hp)
    unfold BoundaryFace
    tauto
  · intro h
    unfold BoundaryFace at h
    rcases h with hb | hi
    · rcases hb with h | h | h | h | h | h
      · exact faceIn_of_same
          (t := s.leftTet) (by simp) h
          (by simp [Move23Site.leftTet, Tet.verts])
          (by simp [Move23Site.leftTet, Tet.verts])
          (by simp [Move23Site.leftTet, Tet.verts])
      · exact faceIn_of_same
          (t := s.rightTet) (by simp) h
          (by simp [Move23Site.rightTet, Tet.verts])
          (by simp [Move23Site.rightTet, Tet.verts])
          (by simp [Move23Site.rightTet, Tet.verts])
      · exact faceIn_of_same
          (t := s.leftTet) (by simp) h
          (by simp [Move23Site.leftTet, Tet.verts])
          (by simp [Move23Site.leftTet, Tet.verts])
          (by simp [Move23Site.leftTet, Tet.verts])
      · exact faceIn_of_same
          (t := s.rightTet) (by simp) h
          (by simp [Move23Site.rightTet, Tet.verts])
          (by simp [Move23Site.rightTet, Tet.verts])
          (by simp [Move23Site.rightTet, Tet.verts])
      · exact faceIn_of_same
          (t := s.leftTet) (by simp) h
          (by simp [Move23Site.leftTet, Tet.verts])
          (by simp [Move23Site.leftTet, Tet.verts])
          (by simp [Move23Site.leftTet, Tet.verts])
      · exact faceIn_of_same
          (t := s.rightTet) (by simp) h
          (by simp [Move23Site.rightTet, Tet.verts])
          (by simp [Move23Site.rightTet, Tet.verts])
          (by simp [Move23Site.rightTet, Tet.verts])
    · exact faceIn_of_same
        (t := s.leftTet) (by simp) hi
        (by simp [Move23Site.leftTet, Tet.verts])
        (by simp [Move23Site.leftTet, Tet.verts])
        (by simp [Move23Site.leftTet, Tet.verts])

private theorem new_local_faces
    (s : Move23Site) (x y z : Nat)
    (hn : [x,y,z].Nodup) :
    FaceIn [s.newTet₀, s.newTet₁, s.newTet₂]
      x y z ↔
      BoundaryFace s x y z ∨
      NewInternalFace s x y z := by
  constructor
  · rintro ⟨t, ht, hp⟩
    have h := s.target_local_face_incidence_cases
      x y z hn ht
      ((Tet.containsTriple_eq_true t x y z).2 hp)
    unfold BoundaryFace NewInternalFace
    tauto
  · intro h
    unfold BoundaryFace NewInternalFace at h
    rcases h with hb | hi
    · rcases hb with h | h | h | h | h | h
      · exact faceIn_of_same
          (t := s.newTet₀) (by simp) h
          (by simp [Move23Site.newTet₀, Tet.verts])
          (by simp [Move23Site.newTet₀, Tet.verts])
          (by simp [Move23Site.newTet₀, Tet.verts])
      · exact faceIn_of_same
          (t := s.newTet₀) (by simp) h
          (by simp [Move23Site.newTet₀, Tet.verts])
          (by simp [Move23Site.newTet₀, Tet.verts])
          (by simp [Move23Site.newTet₀, Tet.verts])
      · exact faceIn_of_same
          (t := s.newTet₁) (by simp) h
          (by simp [Move23Site.newTet₁, Tet.verts])
          (by simp [Move23Site.newTet₁, Tet.verts])
          (by simp [Move23Site.newTet₁, Tet.verts])
      · exact faceIn_of_same
          (t := s.newTet₁) (by simp) h
          (by simp [Move23Site.newTet₁, Tet.verts])
          (by simp [Move23Site.newTet₁, Tet.verts])
          (by simp [Move23Site.newTet₁, Tet.verts])
      · exact faceIn_of_same
          (t := s.newTet₂) (by simp) h
          (by simp [Move23Site.newTet₂, Tet.verts])
          (by simp [Move23Site.newTet₂, Tet.verts])
          (by simp [Move23Site.newTet₂, Tet.verts])
      · exact faceIn_of_same
          (t := s.newTet₂) (by simp) h
          (by simp [Move23Site.newTet₂, Tet.verts])
          (by simp [Move23Site.newTet₂, Tet.verts])
          (by simp [Move23Site.newTet₂, Tet.verts])
    · rcases hi with h | h | h
      · exact faceIn_of_same
          (t := s.newTet₀) (by simp) h
          (by simp [Move23Site.newTet₀, Tet.verts])
          (by simp [Move23Site.newTet₀, Tet.verts])
          (by simp [Move23Site.newTet₀, Tet.verts])
      · exact faceIn_of_same
          (t := s.newTet₀) (by simp) h
          (by simp [Move23Site.newTet₀, Tet.verts])
          (by simp [Move23Site.newTet₀, Tet.verts])
          (by simp [Move23Site.newTet₀, Tet.verts])
      · exact faceIn_of_same
          (t := s.newTet₁) (by simp) h
          (by simp [Move23Site.newTet₁, Tet.verts])
          (by simp [Move23Site.newTet₁, Tet.verts])
          (by simp [Move23Site.newTet₁, Tet.verts])

/-- Exact native 2-to-3 face decomposition.
    Both equivalences use the same native common
    face predicate. -/
theorem exact_native_move23_face_decomposition
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (x y z : Nat)
    (hn : [x,y,z].Nodup) :
    (FaceIn K.tets x y z ↔
      CommonFace K s x y z ∨
      SameTripleVertices x y z s.a s.b s.c) ∧
    (FaceIn (s.replace K).tets x y z ↔
      CommonFace K s x y z ∨
      NewInternalFace s x y z) := by
  constructor
  · rw [old_patch_faces hc s hl,
      old_local_faces s x y z hn]
    unfold CommonFace
    tauto
  · rw [new_patch_faces K s,
      new_local_faces s x y z hn]
    unfold CommonFace
    tauto

end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.exact_native_move23_face_decomposition
