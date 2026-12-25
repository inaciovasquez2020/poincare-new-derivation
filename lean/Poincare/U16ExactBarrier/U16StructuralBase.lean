import Poincare.U16ExactBarrier.U16CoreAssembly
import Poincare.U16ExactBarrier.U16SupportMembership
import Poincare.U16ExactBarrier.U16Move23Sound

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 4000000

theorem list_four_prefix {α : Type} (L : List α)
    (h : 4 ≤ L.length) :
    ∃ a b c d rest, L = a :: b :: c :: d :: rest := by
  cases L with
  | nil => simp at h
  | cons a L =>
    cases L with
    | nil => simp at h
    | cons b L =>
      cases L with
      | nil => simp at h
      | cons c L =>
        cases L with
        | nil => simp at h
        | cons d rest =>
          exact ⟨a,b,c,d,rest,rfl⟩

theorem initial_four_facets
    (u w : Nat)
    (hu : u < 16)
    (hw : w < 16)
    (hne : u ≠ w) :
    U16.Four (facets initial) u w := by
  classical

  have huS : u ∈ vertexSupport initial := by
    exact initial_lt_mem_support hu

  have hwS : w ∈ vertexSupport initial := by
    exact initial_lt_mem_support hw

  have hcount : 4 ≤ edgeIncidence initial u w := by
    apply initial_edge_ge_four <;> assumption

  let L := initial.tets.filter
    (fun t => t.verts.contains u && t.verts.contains w)

  have hlen : 4 ≤ L.length := hcount

  obtain ⟨a,b,c,d,rest,hL⟩ :=
    list_four_prefix L hlen

  have hp : L.Pairwise
      (fun t z => ¬ SameTetVertices t z) :=
    initial_facet_unique.sublist
      List.filter_sublist

  rw [hL] at hp

  have hpa := List.pairwise_cons.mp hp
  have hpb := List.pairwise_cons.mp hpa.2
  have hpc := List.pairwise_cons.mp hpb.2

  have hab : facetOf a ≠ facetOf b := by
    intro h
    exact hpa.1 b (by simp)
      ((facetOf_eq_iff a b).1 h)

  have hac : facetOf a ≠ facetOf c := by
    intro h
    exact hpa.1 c (by simp)
      ((facetOf_eq_iff a c).1 h)

  have had : facetOf a ≠ facetOf d := by
    intro h
    exact hpa.1 d (by simp)
      ((facetOf_eq_iff a d).1 h)

  have hbc : facetOf b ≠ facetOf c := by
    intro h
    exact hpb.1 c (by simp)
      ((facetOf_eq_iff b c).1 h)

  have hbd : facetOf b ≠ facetOf d := by
    intro h
    exact hpb.1 d (by simp)
      ((facetOf_eq_iff b d).1 h)

  have hcd : facetOf c ≠ facetOf d := by
    intro h
    exact hpc.1 d (by simp)
      ((facetOf_eq_iff c d).1 h)

  have hmem (t : Tet) (ht : t ∈ L) :
      facets initial (facetOf t) ∧
      facetOf t u ∧ facetOf t w := by
    have hh : t ∈ initial.tets ∧
        u ∈ t.verts ∧ w ∈ t.verts := by
      simpa [L, List.contains_iff_mem] using ht
    exact ⟨⟨t,hh.1,rfl⟩,hh.2.1,hh.2.2⟩

  refine ⟨facetOf a, facetOf b, facetOf c, facetOf d,
    ⟨hab,hac,had,hbc,hbd,hcd⟩,
    ?_, ?_, ?_, ?_⟩
  · apply hmem
    rw [hL]
    simp
  · apply hmem
    rw [hL]
    simp
  · apply hmem
    rw [hL]
    simp
  · apply hmem
    rw [hL]
    simp

theorem initial_structural_base :
    U16.Base (facets initial) (fun v => v < 16) := by
  constructor

  · rintro f ⟨t,ht,rfl⟩
    cases t with
    | mk a b c d =>
      refine ⟨a,b,c,d,?_,facetOf_q4 a b c d⟩
      have hn := initial_tets_nodup _ ht
      simp [Tet.verts] at hn
      unfold U16.D4
      aesop

  · rintro f v ⟨t,ht,rfl⟩ hv
    exact initial_vertex_bound t ht v hv

  · intro u w hu hw hne
    exact initial_four_facets u w hu hw hne

  · intro v hv
    have hs : v ∈ vertexSupport initial := by
      exact initial_lt_mem_support hv
    rw [mem_vertexSupport_iff] at hs
    simp only [allVerts, List.mem_flatMap] at hs
    obtain ⟨t,ht,hm⟩ := hs
    exact ⟨facetOf t,⟨t,ht,rfl⟩,hm⟩

#print axioms list_four_prefix
#print axioms initial_four_facets
#print axioms initial_structural_base

end Poincare.U16ExactBarrier
