import Poincare.G4RepresentationTransport

namespace Poincare

theorem g4d_tet_nodup_transport
    {t u : Tet}
    (h : SameTetVertices t u)
    (ht : t.verts.Nodup) :
    u.verts.Nodup := by
  have he := (g4c_same_vertices_iff t u).mp h
  have hc : u.verts.toFinset.card = u.verts.length := by
    rw [← he, List.toFinset_card_of_nodup ht]
    rfl
  rw [List.card_toFinset] at hc
  have hs := List.dedup_sublist u.verts
  have hd : u.verts.dedup = u.verts :=
    hs.eq_of_length hc
  have hn := List.nodup_dedup u.verts
  rw [hd] at hn
  exact hn

theorem g4d_no_duplicate_transport
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (hp : K.tets.Pairwise
      (fun t u => ¬ SameTetVertices t u)) :
    L.tets.Pairwise
      (fun t u => ¬ SameTetVertices t u) := by
  unfold G4RepresentationEquivalent at h
  have hn :
      (K.tets.map (fun t => t.verts.toFinset)).Nodup := by
    simpa only [List.Nodup, List.pairwise_map,
      Ne, g4c_same_vertices_iff] using hp
  have hm := h.nodup_iff.mp hn
  simpa only [List.Nodup, List.pairwise_map,
    Ne, g4c_same_vertices_iff] using hm

theorem g4d_closed_core_transport
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (hc : ClosedTriangulationCore K) :
    ClosedTriangulationCore L := by
  refine ⟨?_, g4d_no_duplicate_transport h hc.2.1, ?_⟩
  · intro u hu
    obtain ⟨t, ht, he⟩ :=
      g4b_matching_tet (g4b_representation_symm h) hu
    exact g4d_tet_nodup_transport he (hc.1 t ht)
  · intro a b c habc hface
    obtain ⟨u, hu, ha, hb, hcv⟩ := hface
    obtain ⟨t, ht, he⟩ :=
      g4b_matching_tet (g4b_representation_symm h) hu
    have hinc := hc.2.2 a b c habc
      ⟨t, ht, (he a).mpr ha,
        (he b).mpr hb, (he c).mpr hcv⟩
    exact (g4b_triangle_incidence h a b c).symm.trans hinc

theorem g4d_closed_core_iff
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L) :
    ClosedTriangulationCore K ↔ ClosedTriangulationCore L := by
  exact ⟨g4d_closed_core_transport h,
    g4d_closed_core_transport (g4b_representation_symm h)⟩

end Poincare
