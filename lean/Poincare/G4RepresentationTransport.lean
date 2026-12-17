import Poincare.Validity
import Poincare.TriangulationTopologicalSimplyConnected
import Mathlib.Topology.Homeomorph.Lemmas

namespace Poincare

/-- Equality of represented tetrahedra up to record order
    and arbitrary internal vertex order. -/
def G4RepresentationEquivalent
    (K L : Triangulation) : Prop :=
  (K.tets.map (fun t => t.verts.toFinset)).Perm
    (L.tets.map (fun t => t.verts.toFinset))

theorem g4_face_transport
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (F : Finset Nat) :
    (∃ t : Tet, t ∈ K.tets ∧ F ⊆ t.verts.toFinset) ↔
    (∃ t : Tet, t ∈ L.tets ∧ F ⊆ t.verts.toFinset) := by
  unfold G4RepresentationEquivalent at h
  constructor
  · rintro ⟨t, ht, hf⟩
    have hm : t.verts.toFinset ∈
        L.tets.map (fun u => u.verts.toFinset) :=
      h.mem_iff.mp (List.mem_map.mpr ⟨t, ht, rfl⟩)
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
    refine ⟨u, hu, ?_⟩
    change u.verts.toFinset = t.verts.toFinset at he
    rw [he]
    exact hf
  · rintro ⟨t, ht, hf⟩
    have hm : t.verts.toFinset ∈
        K.tets.map (fun u => u.verts.toFinset) :=
      h.mem_iff.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
    refine ⟨u, hu, ?_⟩
    change u.verts.toFinset = t.verts.toFinset at he
    rw [he]
    exact hf

theorem g4_geometric_space_eq
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L) :
    (triangulationTopologicalGeometricComplex K).space =
      (triangulationTopologicalGeometricComplex L).space := by
  ext x
  rw [mem_triangulationTopologicalGeometricCarrier_iff,
      mem_triangulationTopologicalGeometricCarrier_iff]
  constructor
  · rintro ⟨F, hF, ht, hx⟩
    exact ⟨F, hF, (g4_face_transport h F).mp ht, hx⟩
  · rintro ⟨F, hF, ht, hx⟩
    exact ⟨F, hF, (g4_face_transport h F).mpr ht, hx⟩

theorem g4_representation_homeomorphic
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L) :
    Nonempty
      (triangulationTopologicalGeometricCarrier K ≃ₜ
       triangulationTopologicalGeometricCarrier L) := by
  exact ⟨Homeomorph.setCongr (g4_geometric_space_eq h)⟩

theorem g4_tetrahedron_count
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L) :
    K.tets.length = L.tets.length := by
  unfold G4RepresentationEquivalent at h
  simpa only [List.length_map] using h.length_eq

theorem g4_shelling_profit_arithmetic
    (n1 n2 n3 T B I : Nat)
    (hT : T = 1 + n1 + n2 + n3)
    (hB : B + 2*n3 = 4 + 2*n1)
    (hI : I = n3) :
    B + I ≤ T ↔ n1 + 3 ≤ n2 + 2*n3 := by
  omega

theorem g4b_matching_tet
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    {t : Tet} (ht : t ∈ K.tets) :
    ∃ u ∈ L.tets, SameTetVertices u t := by
  unfold G4RepresentationEquivalent at h
  have hm : t.verts.toFinset ∈
      L.tets.map (fun u => u.verts.toFinset) :=
    h.mem_iff.mp (List.mem_map.mpr ⟨t, ht, rfl⟩)
  obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
  change u.verts.toFinset = t.verts.toFinset at he
  refine ⟨u, hu, ?_⟩
  intro v
  simpa only [List.mem_toFinset] using
    (show v ∈ u.verts.toFinset ↔
      v ∈ t.verts.toFinset by rw [he])

theorem g4b_representation_symm
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L) :
    G4RepresentationEquivalent L K := by
  unfold G4RepresentationEquivalent at *
  exact h.symm

theorem g4b_site_realized
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (s : Move23Site)
    (hs : s.RealizedIn K) :
    s.RealizedIn L := by
  obtain ⟨⟨t, ht, hleft⟩, ⟨u, hu, hright⟩⟩ := hs
  obtain ⟨t', ht', he⟩ := g4b_matching_tet h ht
  obtain ⟨u', hu', hf⟩ := g4b_matching_tet h hu
  exact ⟨⟨t', ht', fun v => (he v).trans (hleft v)⟩,
         ⟨u', hu', fun v => (hf v).trans (hright v)⟩⟩

theorem g4b_new_edge_absent
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (s : Move23Site)
    (hs : s.NewEdgeAbsent K) :
    s.NewEdgeAbsent L := by
  intro t ht hedge
  obtain ⟨u, hu, he⟩ :=
    g4b_matching_tet (g4b_representation_symm h) ht
  exact hs u hu
    ⟨(he s.d).mpr hedge.1, (he s.e).mpr hedge.2⟩

private theorem g4b_filter_length_map
    (xs : List Tet)
    (p : Finset Nat → Bool) :
    ((xs.map (fun t => t.verts.toFinset)).filter p).length =
      (xs.filter (fun t => p t.verts.toFinset)).length := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
      cases hp : p t.verts.toFinset <;>
        simp [hp, ih]

theorem g4b_triangle_incidence
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (a b c : Nat) :
    (K.tets.filter
      (fun t => a ∈ t.verts ∧ b ∈ t.verts ∧ c ∈ t.verts)).length =
    (L.tets.filter
      (fun t => a ∈ t.verts ∧ b ∈ t.verts ∧ c ∈ t.verts)).length := by
  let p : Finset Nat → Bool :=
    fun F => decide (a ∈ F ∧ b ∈ F ∧ c ∈ F)
  unfold G4RepresentationEquivalent at h
  have he := (h.filter p).length_eq
  rw [g4b_filter_length_map K.tets p,
      g4b_filter_length_map L.tets p] at he
  simpa [p] using he

theorem g4b_shared_face_exactly_two
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (s : Move23Site)
    (hs : s.SharedFaceExactlyTwo K) :
    s.SharedFaceExactlyTwo L := by
  unfold Move23Site.SharedFaceExactlyTwo at *
  exact (g4b_triangle_incidence h s.a s.b s.c).symm.trans hs

theorem g4b_move23_legal_transport
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (s : Move23Site)
    (hs : s.LegalIn K) :
    s.LegalIn L := by
  exact ⟨g4b_site_realized h s hs.1,
    g4b_shared_face_exactly_two h s hs.2.1,
    g4b_new_edge_absent h s hs.2.2⟩

theorem g4b_move23_legal_iff
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (s : Move23Site) :
    s.LegalIn K ↔ s.LegalIn L := by
  exact ⟨g4b_move23_legal_transport h s,
    g4b_move23_legal_transport
      (g4b_representation_symm h) s⟩

theorem g4c_same_vertices_iff
    (u v : Tet) :
    SameTetVertices u v ↔
      u.verts.toFinset = v.verts.toFinset := by
  constructor
  · intro h
    ext x
    simpa only [List.mem_toFinset] using h x
  · intro h x
    simpa only [List.mem_toFinset] using
      (show x ∈ u.verts.toFinset ↔
        x ∈ v.verts.toFinset by rw [h])

theorem g4c_boolean_match_iff
    (u v : Tet) :
    sameTetVerticesBool u v = true ↔
      u.verts.toFinset = v.verts.toFinset := by
  exact (sameTetVerticesBool_eq_true_iff u v).trans
    (g4c_same_vertices_iff u v)

theorem g4c_erase_map
    (target : Tet) (xs : List Tet) :
    (eraseFirstSameTet target xs).map
        (fun t => t.verts.toFinset) =
    (xs.map (fun t => t.verts.toFinset)).erase
        target.verts.toFinset := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
      by_cases hb : sameTetVerticesBool t target = true
      · have he := (g4c_boolean_match_iff t target).mp hb
        simp [eraseFirstSameTet, hb, he]
      · have hn : t.verts.toFinset ≠ target.verts.toFinset :=
          fun he => hb ((g4c_boolean_match_iff t target).mpr he)
        simp [eraseFirstSameTet, hb, beq_iff_eq, hn, ih]

theorem g4c_erase_transport
    (target : Tet) (xs ys : List Tet)
    (h : (xs.map (fun t => t.verts.toFinset)).Perm
      (ys.map (fun t => t.verts.toFinset))) :
    ((eraseFirstSameTet target xs).map
      (fun t => t.verts.toFinset)).Perm
    ((eraseFirstSameTet target ys).map
      (fun t => t.verts.toFinset)) := by
  rw [g4c_erase_map, g4c_erase_map]
  exact h.erase target.verts.toFinset

theorem g4c_move23_replace_transport
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (s : Move23Site) :
    G4RepresentationEquivalent (s.replace K) (s.replace L) := by
  unfold G4RepresentationEquivalent at h
  have hleft :=
    g4c_erase_transport s.leftTet K.tets L.tets h
  have hright :=
    g4c_erase_transport s.rightTet
      (eraseFirstSameTet s.leftTet K.tets)
      (eraseFirstSameTet s.leftTet L.tets)
      hleft
  unfold G4RepresentationEquivalent
  simp only [Move23Site.replace, List.map_cons]
  exact List.Perm.cons _ (List.Perm.cons _
    (List.Perm.cons _ hright))

theorem g4c_move23_replace_homeomorphic
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (s : Move23Site) :
    Nonempty
      (triangulationTopologicalGeometricCarrier (s.replace K) ≃ₜ
       triangulationTopologicalGeometricCarrier (s.replace L)) := by
  exact g4_representation_homeomorphic
    (g4c_move23_replace_transport h s)

theorem g4c_move23_legal_and_replace
    {K L : Triangulation}
    (h : G4RepresentationEquivalent K L)
    (s : Move23Site)
    (hs : s.LegalIn K) :
    s.LegalIn L ∧
      G4RepresentationEquivalent (s.replace K) (s.replace L) := by
  exact ⟨g4b_move23_legal_transport h s hs,
    g4c_move23_replace_transport h s⟩

end Poincare
