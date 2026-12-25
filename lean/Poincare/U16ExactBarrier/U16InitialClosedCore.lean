import Poincare.U16ExactBarrier.U16RootSpecialization

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def initialTriangleIncidence (a b c : Nat) : Nat :=
  (initial.tets.filter
    (fun t => a ∈ t.verts ∧ b ∈ t.verts ∧ c ∈ t.verts)).length

theorem initial_tets_nodup :
    ∀ t ∈ initial.tets, t.verts.Nodup := by
  decide

theorem initial_vertex_bound
    (t : Tet) (ht : t ∈ initial.tets)
    (v : Nat) (hv : v ∈ t.verts) :
    v < 16 := by
  apply initial_supported_vertex_lt
  rw [mem_vertexSupport_iff]
  simp only [allVerts, List.mem_flatMap]
  exact ⟨t, ht, hv⟩

theorem initial_triangle_finite :
    ∀ a b c : Fin 16,
      [a.val,b.val,c.val].Nodup →
      initialTriangleIncidence a.val b.val c.val = 0 ∨
      initialTriangleIncidence a.val b.val c.val = 2 := by
  decide +kernel

theorem initial_triangle_exact
    (a b c : Nat)
    (hd : [a,b,c].Nodup)
    (hex : ∃ t ∈ initial.tets,
      a ∈ t.verts ∧ b ∈ t.verts ∧ c ∈ t.verts) :
    initialTriangleIncidence a b c = 2 := by
  obtain ⟨t, ht, ha, hb, hc⟩ := hex
  have hfa := initial_vertex_bound t ht a ha
  have hfb := initial_vertex_bound t ht b hb
  have hfc := initial_vertex_bound t ht c hc

  have hcases := initial_triangle_finite
    ⟨a,hfa⟩ ⟨b,hfb⟩ ⟨c,hfc⟩ hd

  rcases hcases with hz | htwo
  · have hm :
        t ∈ initial.tets.filter
          (fun u =>
            a ∈ u.verts ∧ b ∈ u.verts ∧ c ∈ u.verts) := by
      simp [ht, ha, hb, hc]
    have hne :
        initial.tets.filter
          (fun u =>
            a ∈ u.verts ∧ b ∈ u.verts ∧ c ∈ u.verts) ≠ [] := by
      intro h
      rw [h] at hm
      simp at hm
    have hp := List.length_pos_of_ne_nil hne
    change initialTriangleIncidence a b c > 0 at hp
    exact False.elim ((Nat.ne_of_gt hp) hz)
  · exact htwo

#print axioms initial_tets_nodup
#print axioms initial_vertex_bound
#print axioms initial_triangle_finite
#print axioms initial_triangle_exact

end Poincare.U16ExactBarrier
