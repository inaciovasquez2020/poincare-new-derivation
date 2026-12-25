import Poincare.U16ExactBarrier.U16Move23Sound
import Poincare.Move32CombinatorialFoundation

namespace Poincare.U16ExactBarrier

set_option maxHeartbeats 4000000

theorem move32_edge_saturated
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move32Site)
    (hs : s.LegalIn K)
    (t : Tet)
    (ht : t ∈ K.tets)
    (hd : s.d ∈ t.verts)
    (he : s.e ∈ t.verts) :
    SameTetVertices t s.targetTet₀ ∨
    SameTetVertices t s.targetTet₁ ∨
    SameTetVertices t s.targetTet₂ := by
  classical

  have hfive :=
    hcore.move32Site_distinct s hs.1
  simp at hfive

  obtain ⟨⟨u, hu, hsu⟩,
          ⟨v, hv, hsv⟩,
          ⟨w, hw, hsw⟩⟩ := hs.1

  have ud : s.d ∈ u.verts :=
    (hsu s.d).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have ue : s.e ∈ u.verts :=
    (hsu s.e).2 (by simp [Move32Site.targetTet₀, Tet.verts])

  have vd : s.d ∈ v.verts :=
    (hsv s.d).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have ve : s.e ∈ v.verts :=
    (hsv s.e).2 (by simp [Move32Site.targetTet₁, Tet.verts])

  have wd : s.d ∈ w.verts :=
    (hsw s.d).2 (by simp [Move32Site.targetTet₂, Tet.verts])
  have we : s.e ∈ w.verts :=
    (hsw s.e).2 (by simp [Move32Site.targetTet₂, Tet.verts])

  have huv : u ≠ v := by
    intro h
    have hb : s.b ∈ u.verts :=
      (hsu s.b).2 (by simp [Move32Site.targetTet₀, Tet.verts])
    rw [h] at hb
    have hx := (hsv s.b).1 hb
    simp [Move32Site.targetTet₁, Tet.verts] at hx
    aesop

  have huw : u ≠ w := by
    intro h
    have ha : s.a ∈ u.verts :=
      (hsu s.a).2 (by simp [Move32Site.targetTet₀, Tet.verts])
    rw [h] at ha
    have hx := (hsw s.a).1 ha
    simp [Move32Site.targetTet₂, Tet.verts] at hx
    aesop

  have hvw : v ≠ w := by
    intro h
    have ha : s.a ∈ v.verts :=
      (hsv s.a).2 (by simp [Move32Site.targetTet₁, Tet.verts])
    rw [h] at ha
    have hx := (hsw s.a).1 ha
    simp [Move32Site.targetTet₂, Tet.verts] at hx
    aesop

  by_contra hn

  have htu : t ≠ u := by
    intro h
    apply hn
    exact Or.inl (h.symm ▸ hsu)

  have htv : t ≠ v := by
    intro h
    apply hn
    exact Or.inr (Or.inl (h.symm ▸ hsv))

  have htw : t ≠ w := by
    intro h
    apply hn
    exact Or.inr (Or.inr (h.symm ▸ hsw))

  let L := K.tets.filter
    (fun z => s.d ∈ z.verts ∧ s.e ∈ z.verts)

  have hlen : L.length = 3 := hs.2.1

  have hnodup : [t,u,v,w].Nodup := by
    simp [htu, htv, htw, huv, huw, hvw]

  have hsub : [t,u,v,w] ⊆ L := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simp [L, ht, hd, he]
    · simp [L, hu, ud, ue]
    · simp [L, hv, vd, ve]
    · simp [L, hw, wd, we]

  have hfin :
      ([t,u,v,w] : List Tet).toFinset ⊆ L.toFinset := by
    intro z hz
    exact List.mem_toFinset.mpr
      (hsub (List.mem_toFinset.mp hz))

  have hfour :
      ([t,u,v,w] : List Tet).toFinset.card = 4 := by
    simp [htu, htv, htw, huv, huw, hvw]

  have hbound := Finset.card_le_card hfin
  have hupper : L.toFinset.card ≤ L.length :=
    List.toFinset_card_le L

  omega

#print axioms move32_edge_saturated

end Poincare.U16ExactBarrier
