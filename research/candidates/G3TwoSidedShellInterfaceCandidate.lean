namespace Poincare

/-- A face is represented when all its labels occur in a single simplex.
Unlike vertex-support intersection, this tests lower-dimensional simplices
as well as vertices. -/
def G3FaceInTets (f : List Nat) (ts : List Tet) : Prop :=
  ∃ t ∈ ts, ∀ v ∈ f, v ∈ t.verts

def G3FaceInBoundary (f : List Nat) (fs : List LinkTriangle) : Prop :=
  ∃ t ∈ fs, ∀ v ∈ f, v ∈ t.verts

/-- A one-sided containment consequence of full simplicial intersection.
Every subface of the attaching tetrahedron represented in the indicated
boundary lies in the indicated patch. -/
def G3BoundaryPatch (old : Tet) (fs patch : List LinkTriangle) : Prop :=
  ∀ f : List Nat, (∀ v ∈ f, v ∈ old.verts) →
    G3FaceInBoundary f fs → G3FaceInBoundary f patch

/-- The corresponding restriction on surviving original tetrahedra. -/
def G3ExteriorPatch (old : Tet) (ts : List Tet) (patch : List LinkTriangle) : Prop :=
  ∀ f : List Nat, (∀ v ∈ f, v ∈ old.verts) →
    G3FaceInTets f ts → G3FaceInBoundary f patch

/-- Strip a fresh cone label from any face consisting of old labels. -/
theorem g3_cone_old_face
    (z : Nat) (f : List Nat) (fs : List LinkTriangle)
    (hf : z ∉ f) (h : G3FaceInTets f (g3ConeTets z fs)) :
    G3FaceInBoundary f fs := by
  obtain ⟨t, ht, hsub⟩ := h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  refine ⟨q, hq, ?_⟩
  intro v hv
  have hm := hsub v hv
  change v ∈ z :: q.verts at hm
  rcases List.mem_cons.mp hm with he | he
  · exact (hf (he ▸ hv)).elim
  · exact he

/-- A new cone simplex cannot survive outside the attachment if its old
base is absent from the old intersection patch. No incidence premise. -/
theorem g3_shell_new_cone_face_absent
    (old : Tet) (U : List Tet) (P S : List LinkTriangle)
    (z : Nat) (f : List Nat)
    (hfresh : ∀ t ∈ U, z ∉ t.verts)
    (hf : z ∉ f) (hsub : ∀ v ∈ f, v ∈ old.verts)
    (hbefore : G3BoundaryPatch old P S)
    (hmissing : ¬ G3FaceInBoundary f S) :
    ¬ G3FaceInTets (z :: f) (U ++ g3ConeTets z P) := by
  rintro ⟨t, ht, hmem⟩
  rcases List.mem_append.mp ht with hu | hc
  · exact hfresh t hu (hmem z (by simp))
  · apply hmissing
    apply hbefore f hsub
    apply g3_cone_old_face z f P hf
    exact ⟨t, hc, fun v hv => hmem v (List.mem_cons_of_mem _ hv)⟩

/-- An old face absent from the successor patch cannot survive in either
the exterior or the remaining cone boundary, provided both full-face
interface restrictions hold. -/
theorem g3_shell_absorbed_face_absent
    (old : Tet) (U : List Tet) (P N : List LinkTriangle)
    (z : Nat) (f : List Nat)
    (hf : z ∉ f) (hsub : ∀ v ∈ f, v ∈ old.verts)
    (hafterExterior : G3ExteriorPatch old U N)
    (hafterBoundary : G3BoundaryPatch old P N)
    (hmissing : ¬ G3FaceInBoundary f N) :
    ¬ G3FaceInTets f (U ++ g3ConeTets z P) := by
  rintro ⟨t, ht, hmem⟩
  apply hmissing
  rcases List.mem_append.mp ht with hu | hc
  · exact hafterExterior f hsub ⟨t, hu, hmem⟩
  · exact hafterBoundary f hsub (g3_cone_old_face z f P hf ⟨t, hc, hmem⟩)

/-- One-face attachment, with the old tetrahedron abc d and cone center e.
The new spoke e d is excluded by the old face interface. -/
theorem g3_shell_one_face_of_patch
    (s : Move23Site) (U : List Tet) (P : List LinkTriangle)
    (hcore : ClosedTriangulationCore
      {tets := s.leftTet :: s.rightTet :: (U ++ g3ConeTets s.e P)})
    (hfresh : ∀ t ∈ U, s.e ∉ t.verts)
    (hbefore : G3BoundaryPatch s.leftTet P [⟨s.a,s.b,s.c⟩]) :
    CertifiedPachnerStep
      {tets := s.leftTet :: s.rightTet :: (U ++ g3ConeTets s.e P)}
      {tets := s.newTet₀ :: s.newTet₁ :: s.newTet₂ :: (U ++ g3ConeTets s.e P)} := by
  have hd := s.distinct
  have hde : s.d ≠ s.e := by
    simp at hd
    aesop
  have hempty : ¬ G3FaceInBoundary [s.d] [⟨s.a,s.b,s.c⟩] := by
    intro h
    obtain ⟨q, hq, hmem⟩ := h
    have heq : q = ⟨s.a,s.b,s.c⟩ := by simpa using hq
    subst q
    have hm := hmem s.d (by simp)
    simp [LinkTriangle.verts] at hm
    simp at hd
    aesop
  have h := g3_shell_new_cone_face_absent s.leftTet U P
    [⟨s.a,s.b,s.c⟩] s.e [s.d] hfresh (by simp [Ne.symm hde])
    (by simp [Move23Site.leftTet, Tet.verts]) hbefore hempty
  apply g3_shell_one_face s _ hcore
  intro t ht hp
  apply h
  refine ⟨t, ht, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact hp.2
  · exact hp.1

/-- Two-face attachment: center a, old tetrahedron bcde, absorbed edge de.
Before patch bde,cde; after patch bcd,bce. Both guards follow from
the two-sided full-face interface restrictions. -/
theorem g3_shell_two_faces_of_patch
    (s : Move32Site) (U : List Tet) (P : List LinkTriangle)
    (hd : [s.a,s.b,s.c,s.d,s.e].Nodup)
    (hcore : ClosedTriangulationCore
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: (U ++ g3ConeTets s.a P)})
    (hfresh : ∀ t ∈ U, s.a ∉ t.verts)
    (hbefore : G3BoundaryPatch s.targetTet₂ P [⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩])
    (hafterExterior : G3ExteriorPatch s.targetTet₂ U [⟨s.b,s.c,s.d⟩,⟨s.b,s.c,s.e⟩])
    (hafterBoundary : G3BoundaryPatch s.targetTet₂ P [⟨s.b,s.c,s.d⟩,⟨s.b,s.c,s.e⟩]) :
    CertifiedPachnerStep
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: (U ++ g3ConeTets s.a P)}
      {tets := s.sourceTet₀ :: s.sourceTet₁ :: (U ++ g3ConeTets s.a P)} := by
  have haf : s.a ∉ [s.b,s.c,s.d,s.e] := (List.nodup_cons.mp hd).1
  have hmissingOld : ¬ G3FaceInBoundary [s.b,s.c]
      [⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩] := by
    rintro ⟨q, hq, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hc := hm s.c (by simp)
      simp [LinkTriangle.verts] at hc
      simp at hd
      aesop
    · have hb := hm s.b (by simp)
      simp [LinkTriangle.verts] at hb
      simp at hd
      aesop
  have hmissingNew : ¬ G3FaceInBoundary [s.d,s.e]
      [⟨s.b,s.c,s.d⟩,⟨s.b,s.c,s.e⟩] := by
    rintro ⟨q, hq, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have he := hm s.e (by simp)
      simp [LinkTriangle.verts] at he
      simp at hd
      aesop
    · have hD := hm s.d (by simp)
      simp [LinkTriangle.verts] at hD
      simp at hd
      aesop
  have hn := g3_shell_new_cone_face_absent s.targetTet₂ U P
    [⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩] s.a [s.b,s.c] hfresh
    (fun h => haf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto))
    (by simp [Move32Site.targetTet₂, Tet.verts] <;> aesop)
    hbefore hmissingOld
  have ho := g3_shell_absorbed_face_absent s.targetTet₂ U P
    [⟨s.b,s.c,s.d⟩,⟨s.b,s.c,s.e⟩] s.a [s.d,s.e]
    (fun h => haf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto))
    (by simp [Move32Site.targetTet₂, Tet.verts] <;> aesop)
    hafterExterior hafterBoundary hmissingNew
  apply g3_shell_two_faces s _ hd hcore
  · intro t ht hp
    apply ho
    exact ⟨t, ht, by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hp.1
      · exact hp.2⟩
  · intro t ht hp
    apply hn
    exact ⟨t, ht, by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2⟩

/-- Three-face attachment: center a, old tetrahedron bcde, absorbed e.
The replacement cone tetrahedron has old base bcd. -/
theorem g3_shell_three_faces_of_patch
    (s : Move41Site) (U : List Tet) (P : List LinkTriangle)
    (hcore : ClosedTriangulationCore (s.headStellar (U ++ g3ConeTets s.a P)))
    (hfresh : ∀ t ∈ U, s.a ∉ t.verts)
    (hbefore : G3BoundaryPatch s.sourceTet₃ P
      [⟨s.b,s.c,s.e⟩,⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩])
    (hafterExterior : G3ExteriorPatch s.sourceTet₃ U [⟨s.b,s.c,s.d⟩])
    (hafterBoundary : G3BoundaryPatch s.sourceTet₃ P [⟨s.b,s.c,s.d⟩]) :
    CertifiedPachnerStep (s.headStellar (U ++ g3ConeTets s.a P))
      {tets := s.targetTet :: (U ++ g3ConeTets s.a P)} := by
  have hd := s.distinct
  have haf := (List.nodup_cons.mp hd).1
  have hmissingOld : ¬ G3FaceInBoundary [s.b,s.c,s.d]
      [⟨s.b,s.c,s.e⟩,⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩] := by
    rintro ⟨q, hq, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have hv := hm s.d (by simp)
      simp [LinkTriangle.verts] at hv
      simp at hd
      aesop
    · have hv := hm s.c (by simp)
      simp [LinkTriangle.verts] at hv
      simp at hd
      aesop
    · have hv := hm s.b (by simp)
      simp [LinkTriangle.verts] at hv
      simp at hd
      aesop
  have hmissingNew : ¬ G3FaceInBoundary [s.e] [⟨s.b,s.c,s.d⟩] := by
    rintro ⟨q, hq, hm⟩
    have heq : q = ⟨s.b,s.c,s.d⟩ := by simpa using hq
    subst q
    have hv := hm s.e (by simp)
    simp [LinkTriangle.verts] at hv
    simp at hd
    aesop
  have hn := g3_shell_new_cone_face_absent s.sourceTet₃ U P
    [⟨s.b,s.c,s.e⟩,⟨s.b,s.d,s.e⟩,⟨s.c,s.d,s.e⟩] s.a [s.b,s.c,s.d]
    hfresh (fun h => haf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto))
    (by simp [Move41Site.sourceTet₃, Tet.verts] <;> aesop)
    hbefore hmissingOld
  have ho := g3_shell_absorbed_face_absent s.sourceTet₃ U P
    [⟨s.b,s.c,s.d⟩] s.a [s.e]
    (fun h => haf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto))
    (by simp [Move41Site.sourceTet₃, Tet.verts])
    hafterExterior hafterBoundary hmissingNew
  apply g3_shell_three_faces s _ hcore
  · intro t ht he
    apply ho
    exact ⟨t, ht, by
      intro v hv
      have hEq : v = s.e := by simpa using hv
      simpa [hEq] using he⟩
  · intro t ht hs
    apply hn
    exact ⟨t, ht, by
      intro v hv
      apply (hs v).2
      exact hv⟩

end Poincare

#print axioms Poincare.g3_cone_old_face
#print axioms Poincare.g3_shell_new_cone_face_absent
#print axioms Poincare.g3_shell_absorbed_face_absent
#print axioms Poincare.g3_shell_one_face_of_patch
#print axioms Poincare.g3_shell_two_faces_of_patch
#print axioms Poincare.g3_shell_three_faces_of_patch
