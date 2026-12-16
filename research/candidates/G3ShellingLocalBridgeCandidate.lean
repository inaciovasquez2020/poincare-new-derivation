namespace Poincare

/-- Finite actual bistellar histories, allowing only the already verified
tetrahedron-list permutations between moves. -/
inductive G3ShellSweep : Triangulation → Triangulation → Prop where
  | refl (K : Triangulation) : G3ShellSweep K K
  | perm {K L M : Triangulation} (h : G3ShellSweep K L)
      (hp : L.tets.Perm M.tets) : G3ShellSweep K M
  | step {K L M : Triangulation} (h : G3ShellSweep K L)
      (hs : CertifiedPachnerStep L M) : G3ShellSweep K M

theorem G3ShellSweep.homeomorphic {K L : Triangulation}
    (h : G3ShellSweep K L) :
    Nonempty (triangulationTopologicalGeometricCarrier K ≃ₜ
      triangulationTopologicalGeometricCarrier L) := by
  induction h with
  | refl => exact ⟨Homeomorph.refl _⟩
  | perm h hp ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans (triangulationTopologicalGeometricCarrier_homeomorph_of_perm hp)⟩
  | step h hs ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨f⟩ := hs.homeomorphic
      exact ⟨e.trans f⟩

theorem G3ShellSweep.closedCore {K L : Triangulation}
    (h : G3ShellSweep K L) (hK : ClosedTriangulationCore K) :
    ClosedTriangulationCore L := by
  induction h with
  | refl => exact hK
  | perm h hp ih => exact ih.of_tets_perm hp
  | step h hs ih => exact hs.target_closedCore

theorem G3ShellSweep.snoc_permutationStep {K L M : Triangulation}
    (h : G3ShellSweep K L) (hs : PermutationCertifiedPachnerStep L M) :
    G3ShellSweep K M := by
  obtain ⟨A, B, hLA, hAB, hBM⟩ := hs
  exact .perm (.step (.perm h hLA) hAB) hBM

private theorem g3_self_match (t : Tet) : sameTetVerticesBool t t = true :=
  (sameTetVerticesBool_eq_true_iff t t).2 (fun _ => Iff.rfl)

/-- One shared face: the old tetrahedron and one cone tetrahedron are
at the head. The opposite fresh-to-old edge must be absent in the rest.
No face-incidence equation is assumed. -/
theorem g3_shell_one_face
    (s : Move23Site) (rest : List Tet)
    (hcore : ClosedTriangulationCore
      {tets := s.leftTet :: s.rightTet :: rest})
    (habs : ∀ t ∈ rest, ¬ (s.d ∈ t.verts ∧ s.e ∈ t.verts)) :
    CertifiedPachnerStep
      {tets := s.leftTet :: s.rightTet :: rest}
      {tets := s.newTet₀ :: s.newTet₁ :: s.newTet₂ :: rest} := by
  let K : Triangulation := {tets := s.leftTet :: s.rightTet :: rest}
  have hd := s.distinct
  have habc : [s.a, s.b, s.c].Nodup := by
    simp at hd ⊢
    aesop
  have hlegal : s.LegalIn K := by
    refine ⟨⟨⟨s.leftTet, by simp [K], fun _ => Iff.rfl⟩,
      ⟨s.rightTet, by simp [K], fun _ => Iff.rfl⟩⟩, ?_, ?_⟩
    · exact hcore.2.2 s.a s.b s.c habc
        ⟨s.leftTet, by simp [K], by simp [Move23Site.leftTet, Tet.verts]⟩
    · intro t ht
      change t ∈ s.leftTet :: s.rightTet :: rest at ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · simp_all [Move23Site.leftTet, Tet.verts, eq_comm]
      · simp_all [Move23Site.rightTet, Tet.verts, eq_comm]
      · exact habs t ht
  have heq : s.replace K =
      {tets := s.newTet₀ :: s.newTet₁ :: s.newTet₂ :: rest} := by
    simp [Move23Site.replace, K, eraseFirstSameTet, g3_self_match]
  have h := CertifiedPachnerStep.move23 hcore s hlegal
  rw [heq] at h
  exact h

/-- Two shared faces: two cone tetrahedra and the old tetrahedron.
The survivor list avoids the absorbed edge and the replacement triangle.
The exact degree-three star is derived by filtering the actual list. -/
theorem g3_shell_two_faces
    (s : Move32Site) (rest : List Tet)
    (hd : [s.a, s.b, s.c, s.d, s.e].Nodup)
    (hcore : ClosedTriangulationCore
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: rest})
    (hstar : ∀ t ∈ rest, ¬ (s.d ∈ t.verts ∧ s.e ∈ t.verts))
    (habs : ∀ t ∈ rest,
      ¬ (s.a ∈ t.verts ∧ s.b ∈ t.verts ∧ s.c ∈ t.verts)) :
    CertifiedPachnerStep
      {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: rest}
      {tets := s.sourceTet₀ :: s.sourceTet₁ :: rest} := by
  let K : Triangulation :=
    {tets := s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: rest}
  have hnil : (rest.filter (fun t =>
      s.d ∈ t.verts ∧ s.e ∈ t.verts)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    simp [hstar t ht]
  have hlegal : s.LegalIn K := by
    refine ⟨⟨⟨s.targetTet₀, by simp [K], fun _ => Iff.rfl⟩,
      ⟨s.targetTet₁, by simp [K], fun _ => Iff.rfl⟩,
      ⟨s.targetTet₂, by simp [K], fun _ => Iff.rfl⟩⟩, ?_, ?_⟩
    · have h0 : decide (s.d ∈ s.targetTet₀.verts ∧ s.e ∈ s.targetTet₀.verts) = true := by
        simp [Move32Site.targetTet₀, Tet.verts]
      have h1 : decide (s.d ∈ s.targetTet₁.verts ∧ s.e ∈ s.targetTet₁.verts) = true := by
        simp [Move32Site.targetTet₁, Tet.verts]
      have h2 : decide (s.d ∈ s.targetTet₂.verts ∧ s.e ∈ s.targetTet₂.verts) = true := by
        simp [Move32Site.targetTet₂, Tet.verts]
      change ((s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: rest).filter
        (fun t => decide (s.d ∈ t.verts ∧ s.e ∈ t.verts))).length = 3
      simp only [List.filter_cons, h0, h1, h2, hnil] <;> rfl
    · have hna : s.a ∉ [s.b, s.c, s.d, s.e] :=
        (List.nodup_cons.mp hd).1
      have htail := (List.nodup_cons.mp hd).2
      have hnb : s.b ∉ [s.c, s.d, s.e] :=
        (List.nodup_cons.mp htail).1
      have hnc : s.c ∉ [s.d, s.e] :=
        (List.nodup_cons.mp (List.nodup_cons.mp htail).2).1
      intro t ht
      change t ∈ s.targetTet₀ :: s.targetTet₁ :: s.targetTet₂ :: rest at ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | ht
      · intro hf
        have hc : s.c ∈ [s.a, s.b, s.d, s.e] := hf.2.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h | h | h
        · exact hna (by simp [h])
        · exact hnb (by simp [h])
        · exact hnc (by simp [h])
        · exact hnc (by simp [h])
      · intro hf
        have hb : s.b ∈ [s.a, s.c, s.d, s.e] := hf.2.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h | h | h | h
        · exact hna (by simp [h])
        · exact hnb (by simp [h])
        · exact hnb (by simp [h])
        · exact hnb (by simp [h])
      · intro hf
        exact hna hf.1
      · exact habs t ht
  have heq : s.replace K =
      {tets := s.sourceTet₀ :: s.sourceTet₁ :: rest} := by
    simp [Move32Site.replace, Move32Site.unchangedTets, K,
      eraseFirstSameTet, g3_self_match]
  have h := CertifiedPachnerStep.move32 hcore s hlegal
  rw [heq] at h
  exact h

private theorem g3_filter_one {α : Type} (p : α → Bool) (l : List α)
    (hpair : l.Pairwise (fun x y => ¬ (p x = true ∧ p y = true)))
    (hex : ∃ x ∈ l, p x = true) : (l.filter p).length = 1 := by
  induction l with
  | nil => simp at hex
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hpair
    cases hp : p x with
    | false =>
      apply (show (l.filter p).length = 1 → _ by simp [hp])
      apply ih hl
      simpa [hp] using hex
    | true =>
      have hnil : l.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        exact fun hpy => hx y hy ⟨hp, hpy⟩
      simp [hp, hnil]

/-- Three shared faces: three cone tetrahedra and one old tetrahedron.
The absorbed vertex is absent from the rest, and the replacement
tetrahedron is not represented in the rest. -/
theorem g3_shell_three_faces
    (s : Move41Site) (rest : List Tet)
    (hcore : ClosedTriangulationCore (s.headStellar rest))
    (hstar : ∀ t ∈ rest, s.e ∉ t.verts)
    (habs : ∀ t ∈ rest, ¬ SameTetVertices t s.targetTet) :
    CertifiedPachnerStep (s.headStellar rest)
      {tets := s.targetTet :: rest} := by
  have hlegal : s.LegalIn (s.headStellar rest) := by
    refine ⟨hcore, ?_, s.sourceDistinct,
      s.headStellar_center_saturated rest hstar, ?_⟩
    · intro source hs
      apply g3_filter_one
      · apply hcore.2.1.imp
        intro t u hne hm
        have ht := (sameTetVerticesBool_eq_true_iff t source).mp hm.1
        have hu := (sameTetVerticesBool_eq_true_iff u source).mp hm.2
        exact hne (fun v => (ht v).trans (hu v).symm)
      · exact ⟨source, List.mem_append_left _ hs, g3_self_match source⟩
    · intro t ht hm
      change t ∈ s.sourceTets ++ rest at ht
      rcases List.mem_append.mp ht with ht | ht
      · have he : s.e ∈ t.verts := by
          simp [Move41Site.sourceTets] at ht
          rcases ht with rfl | rfl | rfl | rfl <;>
            simp [Move41Site.sourceTet₀, Move41Site.sourceTet₁,
              Move41Site.sourceTet₂, Move41Site.sourceTet₃, Tet.verts]
        have hd := s.distinct
        have hnot : s.e ∉ s.targetTet.verts := by
          simp_all [Move41Site.targetTet, Tet.verts, eq_comm]
        exact hnot ((hm s.e).mp he)
      · exact habs t ht hm
  have h := CertifiedPachnerStep.move41 hcore s hlegal
  rw [s.replace_headStellar_exact rest] at h
  exact h

/-- A represented profitable cone endpoint reached by actual certified moves
and list permutations is genuine topology-preserving descent.
No existence of a sweep is assumed as a global theorem. -/
theorem g3_shell_sweep_profitable_descent
    {K L : Triangulation}
    (hKcore : ClosedTriangulationCore K)
    (hpath : G3ShellSweep K L)
    (exterior region : List Tet) (boundary : List LinkTriangle) (z : Nat)
    (hK : K.tets.Perm (exterior ++ region))
    (hL : L.tets.Perm (exterior ++ g3ConeTets z boundary))
    (hInterface : g3TetSupport exterior ∩ g3TetSupport region =
      g3BoundarySupport boundary)
    (hFresh : z ∉ g3TetSupport K.tets)
    (hBoundary : boundary ≠ [])
    (hprofit : boundary.length + (g3InteriorVertices region boundary).card ≤
      region.length) :
    ClosedTriangulationCore L ∧ PhiSupport L < PhiSupport K ∧
      Nonempty (triangulationTopologicalGeometricCarrier K ≃ₜ
        triangulationTopologicalGeometricCarrier L) := by
  have hLcore := hpath.closedCore hKcore
  exact ⟨hLcore, (g3_represented_cone_profit_iff hKcore hLcore
    exterior region boundary z hK hL hInterface hFresh hBoundary).2 hprofit,
    hpath.homeomorphic⟩

end Poincare

#print axioms Poincare.G3ShellSweep.homeomorphic
#print axioms Poincare.G3ShellSweep.closedCore
#print axioms Poincare.G3ShellSweep.snoc_permutationStep
#print axioms Poincare.g3_shell_one_face
#print axioms Poincare.g3_shell_two_faces
#print axioms Poincare.g3_shell_three_faces
#print axioms Poincare.g3_shell_sweep_profitable_descent
