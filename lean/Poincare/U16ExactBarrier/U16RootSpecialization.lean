import Poincare.U16ExactBarrier.U16StructuralRoot

namespace Poincare.U16ExactBarrier

theorem initial_support_exact :
    vertexSupport initial = List.range 16 ∨
    (vertexSupport initial).toFinset =
      (List.range 16).toFinset := by
  right
  decide

theorem initial_supported_vertex_lt
    {v : Nat} (hv : v ∈ vertexSupport initial) :
    v < 16 := by
  rcases initial_support_exact with h | h
  · rw [h] at hv
    simpa using hv
  · have hm : v ∈ (vertexSupport initial).toFinset := by
      simpa using hv
    rw [h] at hm
    simpa using hm

theorem edgeIncidence_symm
    (K : Triangulation) (a b : Nat) :
    edgeIncidence K a b = edgeIncidence K b a := by
  simp [edgeIncidence, Bool.and_comm]

theorem initial_edge_ge_four
    {a b : Nat}
    (ha : a < 16) (hb : b < 16)
    (hne : a ≠ b) :
    4 ≤ edgeIncidence initial a b := by
  have forward (u v : Nat)
      (hu : u < 16) (hv : v < 16)
      (huv : u < v) :
      4 ≤ edgeIncidence initial u v := by
    have hm : (u,v) ∈ originalEdges := by
      simp [originalEdges, hu, hv, huv]
    have hh :=
      List.all_eq_true.mp original_edge_degree_minimum
        (u,v) hm
    simpa using hh
  by_cases hab : a < b
  · exact forward a b ha hb hab
  · rw [edgeIncidence_symm]
    exact forward b a hb ha (by omega)

theorem initial_completeSkeleton :
    CompleteOneSkeleton initial := by
  intro a b ha hb hne
  have hdeg := initial_edge_ge_four
    (initial_supported_vertex_lt ha)
    (initial_supported_vertex_lt hb) hne
  have hn :
      initial.tets.filter
        (fun t => t.verts.contains a &&
          t.verts.contains b) ≠ [] := by
    intro hz
    change 4 ≤
      (initial.tets.filter
        (fun t => t.verts.contains a &&
          t.verts.contains b)).length at hdeg
    rw [hz] at hdeg
    simp at hdeg
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨t, by simpa using ht⟩

theorem initial_excludes_move23
    (s : Move23Site) :
    ¬ s.LegalIn initial :=
  completeSkeleton_excludes_move23
    initial_completeSkeleton s

theorem initial_excludes_move32
    (hcore : ClosedTriangulationCore initial)
    (s : Move32Site) :
    ¬ s.LegalIn initial := by
  intro hs
  have hdne : s.d ≠ s.e := by
    have h := hcore.move32Site_distinct s hs.1
    simp at h
    aesop
  obtain ⟨t, ht, hm⟩ := hs.1.1
  have hd : s.d ∈ vertexSupport initial := by
    rw [mem_vertexSupport_iff]
    exact List.mem_flatMap.mpr
      ⟨t, ht, (hm s.d).2
        (by simp [Move32Site.targetTet₀, Tet.verts])⟩
  have he : s.e ∈ vertexSupport initial := by
    rw [mem_vertexSupport_iff]
    exact List.mem_flatMap.mpr
      ⟨t, ht, (hm s.e).2
        (by simp [Move32Site.targetTet₀, Tet.verts])⟩
  have hdeg := initial_edge_ge_four
    (initial_supported_vertex_lt hd)
    (initial_supported_vertex_lt he) hdne
  have hthree :
      edgeIncidence initial s.d s.e = 3 := by
    simpa [edgeIncidence,
      Move32Site.SharedEdgeExactlyThree] using hs.2.1
  omega

#print axioms initial_support_exact
#print axioms initial_supported_vertex_lt
#print axioms edgeIncidence_symm
#print axioms initial_edge_ge_four
#print axioms initial_completeSkeleton
#print axioms initial_excludes_move23
#print axioms initial_excludes_move32

end Poincare.U16ExactBarrier
