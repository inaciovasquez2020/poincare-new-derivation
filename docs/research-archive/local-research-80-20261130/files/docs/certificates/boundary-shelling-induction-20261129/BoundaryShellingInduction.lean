import Poincare.MoveSupportObstruction
import Poincare.Move41TopologyPreservingDescent
import Poincare.Move32TopologyPreservingDescent
import Poincare.Move23SimpleBistellarData
import Poincare.GlobalEdgeCyclicFan
import Poincare.GlobalMove32SharedEdgeThreeTetSaturation
import Mathlib.Tactic
import Poincare.Move41FourSourceCenterDegree
import Poincare.Move41FourSourceCenterSaturation
import Poincare.Move41CombinatorialFoundation
import Poincare.TriangulationTopologicalHomeomorphTransport


namespace Poincare.StabilizedSequence

/-- Legal stabilized paths using actual repository
    bistellar replacements. The inverse 4-1 constructor
    represents a certified inverse step, not yet an
    existence theorem for fresh stellar insertion. -/
inductive LegalPath :
    Triangulation → Triangulation → Prop
  | refl (K : Triangulation) :
      LegalPath K K

  | move23 {K L : Triangulation}
      (path : LegalPath K L)
      (core : ClosedTriangulationCore L)
      (s : Move23Site)
      (legal : s.LegalIn L) :
      LegalPath K (s.replace L)

  | move32 {K L : Triangulation}
      (path : LegalPath K L)
      (core : ClosedTriangulationCore L)
      (s : Move32Site)
      (legal : s.LegalIn L) :
      LegalPath K (s.replace L)

  | move41 {K L : Triangulation}
      (path : LegalPath K L)
      (core : ClosedTriangulationCore L)
      (s : Move41Site)
      (legal : s.LegalIn L) :
      LegalPath K (s.replace L)

  | move14 {K L M : Triangulation}
      (path : LegalPath K L)
      (core : ClosedTriangulationCore M)
      (s : Move41Site)
      (legal : s.LegalIn M)
      (inverse : s.replace M = L) :
      LegalPath K M

theorem preserves_closedCore
    {K L : Triangulation}
    (path : LegalPath K L)
    (core : ClosedTriangulationCore K) :
    ClosedTriangulationCore L := by
  induction path with
  | refl => exact core
  | move23 _ hc s hl _ =>
      exact hc.move23Site_replace_closedCore s hl
  | move32 _ hc s hl _ =>
      exact hc.move32Site_replace_closedCore s hl
  | move41 _ hc s hl _ =>
      exact hc.move41Site_replace_closedCore s hl
  | move14 _ hc _ _ _ _ =>
      exact hc

theorem trans
    {K L M : Triangulation}
    (hKL : LegalPath K L)
    (hLM : LegalPath L M) :
    LegalPath K M := by
  induction hLM with
  | refl => exact hKL
  | move23 _ hc s hl ih =>
      exact LegalPath.move23 ih hc s hl
  | move32 _ hc s hl ih =>
      exact LegalPath.move32 ih hc s hl
  | move41 _ hc s hl ih =>
      exact LegalPath.move41 ih hc s hl
  | move14 _ hc s hl heq ih =>
      exact LegalPath.move14 ih hc s hl heq

theorem of_move23_move32_sequence
    {K L : Triangulation}
    (path : LegalMove23Move32Sequence K L) :
    LegalPath K L := by
  induction path with
  | refl => exact LegalPath.refl _
  | move23 _ hc s hl ih =>
      exact LegalPath.move23 ih hc s hl
  | move32 _ hc s hl ih =>
      exact LegalPath.move32 ih hc s hl

theorem preserves_carrier
    {K L : Triangulation}
    (path : LegalPath K L) :
    Nonempty
      (triangulationTopologicalGeometricCarrier K ≃ₜ
        triangulationTopologicalGeometricCarrier L) := by
  induction path with
  | refl =>
      exact ⟨Homeomorph.refl _⟩
  | move23 _ hc s hl ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans
        (hc.move23GeometricCarrierHomeomorph s hl)⟩
  | move32 _ hc s hl ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans
        (hc.move32GeometricCarrierHomeomorph s hl)⟩
  | move41 _ hc s hl ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans
        (hc.move41GeometricCarrierHomeomorph s hl)⟩
  | move14 _ hc s hl heq ih =>
      obtain ⟨e⟩ := ih
      have h :=
        (hc.move41GeometricCarrierHomeomorph s hl).symm
      rw [heq] at h
      exact ⟨e.trans h⟩

/-- A profitable certified stabilized sequence gives
    an actual topology-preserving descent witness. -/
theorem strict_descent_certificate
    {K L : Triangulation}
    (core : ClosedTriangulationCore K)
    (path : LegalPath K L)
    (profit : PhiSupport L < PhiSupport K) :
    ClosedTriangulationCore L ∧
      PhiSupport L < PhiSupport K ∧
      Nonempty
        (triangulationTopologicalGeometricCarrier K ≃ₜ
          triangulationTopologicalGeometricCarrier L) := by
  exact ⟨preserves_closedCore path core,
    profit, preserves_carrier path⟩

/-- Preparation and reduction can be composed without
    introducing additional topological hypotheses. -/
theorem prepared_descent
    {K L M : Triangulation}
    (core : ClosedTriangulationCore K)
    (prepare : LegalPath K L)
    (reduce : LegalPath L M)
    (profit : PhiSupport M < PhiSupport K) :
    ClosedTriangulationCore M ∧
      PhiSupport M < PhiSupport K ∧
      Nonempty
        (triangulationTopologicalGeometricCarrier K ≃ₜ
          triangulationTopologicalGeometricCarrier M) := by
  exact strict_descent_certificate core
    (trans prepare reduce) profit

end Poincare.StabilizedSequence



namespace Poincare

/-!
# Canonical head-tetrahedron stellar subdivision

This module constructs the four actual `Tet` records of a 1→4 stellar
subdivision in the repository's list representation. The canonical 4→1
replacement recovers the original list *exactly*, not merely as an unordered
set. Freshness of the new center in the unchanged exterior certifies that
its complete tetrahedron star lies in the four inserted tetrahedra.

The subdivision preserves the closed core and certifies a `1 → 4` step
when the center is fresh in the unchanged tetrahedra.
-/

/-- Four distinct source tetrahedra in the order that the repository's
`Move41Site.unchangedTets` algorithm erases them. -/
def Move41Site.headStellar (s : Move41Site) (rest : List Tet) : Triangulation :=
  { tets := s.sourceTet₀ :: s.sourceTet₁ :: s.sourceTet₂ :: s.sourceTet₃ :: rest }

/-- The canonical 4→1 replacement of the explicit head subdivision recovers
the original tetrahedron list, with its ordering unchanged. -/
theorem Move41Site.replace_headStellar_exact
    (s : Move41Site) (rest : List Tet) :
    s.replace (s.headStellar rest) =
      { tets := s.targetTet :: rest } := by
  have hself (τ : Tet) : sameTetVerticesBool τ τ = true :=
    (sameTetVerticesBool_eq_true_iff τ τ).2 (fun _ => Iff.rfl)
  simp [Move41Site.replace, Move41Site.unchangedTets,
    Move41Site.headStellar, eraseFirstSameTet, hself]

/-- If the center vertex is absent from the unchanged exterior, every
tetrahedron containing it in the constructed subdivision belongs to
the four-tetrahedron stellar star. No closed-core claim is used. -/
theorem Move41Site.headStellar_center_saturated
    (s : Move41Site) (rest : List Tet)
    (hfresh : ∀ τ ∈ rest, s.e ∉ τ.verts) :
    ∀ τ ∈ (s.headStellar rest).tets,
      s.e ∈ τ.verts →
      ∃ ρ ∈ s.sourceTets, SameTetVertices τ ρ := by
  intro τ hmem hcenter
  simp only [Move41Site.headStellar, List.mem_cons] at hmem
  rcases hmem with h0 | h1 | h2 | h3 | hrest
  · subst τ
    exact ⟨s.sourceTet₀, by simp [Move41Site.sourceTets], fun _ => Iff.rfl⟩
  · subst τ
    exact ⟨s.sourceTet₁, by simp [Move41Site.sourceTets], fun _ => Iff.rfl⟩
  · subst τ
    exact ⟨s.sourceTet₂, by simp [Move41Site.sourceTets], fun _ => Iff.rfl⟩
  · subst τ
    exact ⟨s.sourceTet₃, by simp [Move41Site.sourceTets], fun _ => Iff.rfl⟩
  · exact False.elim ((hfresh τ hrest) hcenter)

/-- The actual `Move41Site` for a subdivision of a specific tetrahedron
with an explicitly distinct new vertex. -/
def Tet.freshStellarSite
    (τ : Tet) (x : Nat)
    (hdist : [τ.v0, τ.v1, τ.v2, τ.v3, x].Nodup) : Move41Site :=
  { a := τ.v0, b := τ.v1, c := τ.v2, d := τ.v3, e := x,
    distinct := hdist }

@[simp] theorem Tet.freshStellarSite_target
    (τ : Tet) (x : Nat)
    (hdist : [τ.v0, τ.v1, τ.v2, τ.v3, x].Nodup) :
    (τ.freshStellarSite x hdist).targetTet = τ := by
  cases τ
  rfl

/-- An explicitly fresh subdivision of the first tetrahedron is an exact
predecessor of the original *list-valued* triangulation. -/
theorem Tet.freshHeadStellar_replace_exact
    (τ : Tet) (x : Nat)
    (hdist : [τ.v0, τ.v1, τ.v2, τ.v3, x].Nodup)
    (rest : List Tet) :
    (τ.freshStellarSite x hdist).replace
      ((τ.freshStellarSite x hdist).headStellar rest) =
      ({ tets := τ :: rest } : Triangulation) := by
  rw [Move41Site.replace_headStellar_exact]
  simp

private theorem Move41Site.sourceVertsNodup (s : Move41Site) :
    ∀ τ ∈ s.sourceTets, τ.verts.Nodup := by
  intro τ hτ
  have hd := s.distinct
  simp [Move41Site.sourceTets] at hτ
  rcases hτ with rfl | rfl | rfl | rfl <;>
    simp_all [Move41Site.sourceTet₀, Move41Site.sourceTet₁,
      Move41Site.sourceTet₂, Move41Site.sourceTet₃, Tet.verts]

private theorem Move41Site.sourceCenter (s : Move41Site) :
    ∀ τ ∈ s.sourceTets, s.e ∈ τ.verts := by
  intro τ hτ
  simp [Move41Site.sourceTets] at hτ
  rcases hτ with rfl | rfl | rfl | rfl <;>
    simp [Move41Site.sourceTet₀, Move41Site.sourceTet₁,
      Move41Site.sourceTet₂, Move41Site.sourceTet₃, Tet.verts]

theorem Move41Site.sourceDistinct (s : Move41Site) :
    s.sourceTets.Pairwise (fun τ σ => ¬ SameTetVertices τ σ) := by
  simp [Move41Site.sourceTets]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals intro h
  · have hc := h s.c
    have hd := s.distinct
    simp_all [Move41Site.sourceTet₀, Move41Site.sourceTet₁, Tet.verts, eq_comm]
  · have hb := h s.b
    have hd := s.distinct
    simp_all [Move41Site.sourceTet₀, Move41Site.sourceTet₂, Tet.verts, eq_comm]
  · have ha := h s.a
    have hd := s.distinct
    simp_all [Move41Site.sourceTet₀, Move41Site.sourceTet₃, Tet.verts, eq_comm]
  · have hb := h s.b
    have hd := s.distinct
    simp_all [Move41Site.sourceTet₁, Move41Site.sourceTet₂, Tet.verts, eq_comm]
  · have ha := h s.a
    have hd := s.distinct
    simp_all [Move41Site.sourceTet₁, Move41Site.sourceTet₃, Tet.verts, eq_comm]
  · have ha := h s.a
    have hd := s.distinct
    simp_all [Move41Site.sourceTet₂, Move41Site.sourceTet₃, Tet.verts, eq_comm]

set_option maxHeartbeats 10000000 in
private theorem Move41Site.stellarLocalIncidence (s : Move41Site)
    (x y z : Nat) (hxyz : [x, y, z].Nodup)
    (hx : x ∈ [s.a, s.b, s.c, s.d, s.e])
    (hy : y ∈ [s.a, s.b, s.c, s.d, s.e])
    (hz : z ∈ [s.a, s.b, s.c, s.d, s.e]) :
    let p := fun τ : Tet => decide (x ∈ τ.verts ∧ y ∈ τ.verts ∧ z ∈ τ.verts)
    if s.e ∈ [x, y, z] then (s.sourceTets.filter p).length = 2
    else (s.sourceTets.filter p).length = ([s.targetTet].filter p).length := by
  have hd := s.distinct
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Move41Site.sourceTets, Move41Site.sourceTet₀, Move41Site.sourceTet₁,
      Move41Site.sourceTet₂, Move41Site.sourceTet₃, Move41Site.targetTet, Tet.verts, eq_comm]

/-- Subdividing the head tetrahedron at a center fresh in the exterior
preserves nondegeneracy, distinct tetrahedra, and two-fold face incidence. -/
theorem Move41Site.headStellar_closedCore (s : Move41Site) (rest : List Tet)
    (hcore : ClosedTriangulationCore { tets := s.targetTet :: rest })
    (hfresh : ∀ τ ∈ rest, s.e ∉ τ.verts) :
    ClosedTriangulationCore (s.headStellar rest) := by
  change ClosedTriangulationCore { tets := s.sourceTets ++ rest }
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    rcases List.mem_append.mp hτ with hs | hr
    · exact s.sourceVertsNodup τ hs
    · exact hcore.1 τ (List.mem_cons_of_mem _ hr)
  · apply List.pairwise_append.mpr
    refine ⟨s.sourceDistinct, (List.pairwise_cons.mp hcore.2.1).2, ?_⟩
    intro τ hs σ hr hsame
    exact hfresh σ hr ((hsame s.e).mp (s.sourceCenter τ hs))
  · intro x y z hxyz hrepresented
    let p := fun τ : Tet => decide (x ∈ τ.verts ∧ y ∈ τ.verts ∧ z ∈ τ.verts)
    change ((s.sourceTets ++ rest).filter p).length = 2
    have labels (τ : Tet) (hτ : τ ∈ s.targetTet :: s.sourceTets)
        (v : Nat) (hv : v ∈ τ.verts) : v ∈ [s.a, s.b, s.c, s.d, s.e] := by
      simp [Move41Site.sourceTets] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl <;>
        simp [Move41Site.targetTet, Move41Site.sourceTet₀, Move41Site.sourceTet₁,
          Move41Site.sourceTet₂, Move41Site.sourceTet₃, Tet.verts] at hv ⊢ <;> tauto
    have localTable (τ : Tet) (hτ : τ ∈ s.targetTet :: s.sourceTets)
        (hp : x ∈ τ.verts ∧ y ∈ τ.verts ∧ z ∈ τ.verts) :
        if s.e ∈ [x, y, z] then (s.sourceTets.filter p).length = 2
        else (s.sourceTets.filter p).length = ([s.targetTet].filter p).length :=
      s.stellarLocalIncidence x y z hxyz
        (labels τ hτ x hp.1) (labels τ hτ y hp.2.1) (labels τ hτ z hp.2.2)
    rw [List.filter_append, List.length_append]
    by_cases he : s.e ∈ [x, y, z]
    · have noRest (τ : Tet) (hτ : τ ∈ rest) :
          ¬ (x ∈ τ.verts ∧ y ∈ τ.verts ∧ z ∈ τ.verts) := by
        intro hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h | h
        · exact hfresh τ hτ (h ▸ hp.1)
        · exact hfresh τ hτ (h ▸ hp.2.1)
        · exact hfresh τ hτ (h ▸ hp.2.2)
      have hrest : rest.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro τ hτ
        simp [p, noRest τ hτ]
      obtain ⟨τ, hτ, hp⟩ := hrepresented
      rcases List.mem_append.mp hτ with hs | hr
      · simpa [he, hrest] using localTable τ (List.mem_cons_of_mem _ hs) hp
      · exact (noRest τ hr hp).elim
    · have hcounts :
          (s.sourceTets.filter p).length = ([s.targetTet].filter p).length := by
        by_cases hlocal : ∃ τ ∈ s.targetTet :: s.sourceTets, p τ = true
        · obtain ⟨τ, hτ, hp⟩ := hlocal
          simpa [he] using localTable τ hτ (of_decide_eq_true hp)
        · have emptyFilter (L : List Tet) (hsub : ∀ τ ∈ L,
              τ ∈ s.targetTet :: s.sourceTets) : L.filter p = [] := by
            rw [List.filter_eq_nil_iff]
            intro τ hτ
            exact fun hp => hlocal ⟨τ, hsub τ hτ, hp⟩
          rw [emptyFilter s.sourceTets (fun τ hτ => List.mem_cons_of_mem _ hτ),
            emptyFilter [s.targetTet] (by simp)]
      have hold : ∃ τ ∈ s.targetTet :: rest,
          x ∈ τ.verts ∧ y ∈ τ.verts ∧ z ∈ τ.verts := by
        obtain ⟨τ, hτ, hp⟩ := hrepresented
        rcases List.mem_append.mp hτ with hs | hr
        · have hmem : τ ∈ s.sourceTets.filter p :=
            List.mem_filter.mpr ⟨hs, decide_eq_true hp⟩
          have hpos := List.length_pos_iff_exists_mem.mpr ⟨τ, hmem⟩
          rw [hcounts] at hpos
          obtain ⟨σ, hσ⟩ := List.length_pos_iff_exists_mem.mp hpos
          obtain ⟨hσhead, hσp⟩ := List.mem_filter.mp hσ
          have hEq : σ = s.targetTet := by simpa using hσhead
          subst σ
          exact ⟨s.targetTet, by simp, of_decide_eq_true hσp⟩
        · exact ⟨τ, List.mem_cons_of_mem _ hr, hp⟩
      have htwo := hcore.2.2 x y z hxyz hold
      change (([s.targetTet] ++ rest).filter p).length = 2 at htwo
      rw [List.filter_append, List.length_append] at htwo
      rwa [hcounts]

private theorem filter_length_one_of_pairwise {α : Type} (p : α → Bool) (L : List α)
    (hpair : L.Pairwise (fun x y => ¬ (p x = true ∧ p y = true)))
    (hex : ∃ x ∈ L, p x = true) : (L.filter p).length = 1 := by
  induction L with
  | nil => simp at hex
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.pairwise_cons.mp hpair
    cases hp : p x with
    | false =>
      apply (show (L.filter p).length = 1 → _ by simp [hp])
      apply ih hL
      simpa [hp] using hex
    | true =>
      have hnil : L.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        exact fun hpy => hx y hy ⟨hp, hpy⟩
      simp [hp, hnil]

/-- The canonical inverse is legal in the freshly subdivided core. -/
theorem Move41Site.headStellar_legal (s : Move41Site) (rest : List Tet)
    (hcore : ClosedTriangulationCore { tets := s.targetTet :: rest })
    (hfresh : ∀ τ ∈ rest, s.e ∉ τ.verts) :
    s.LegalIn (s.headStellar rest) := by
  have hnew := s.headStellar_closedCore rest hcore hfresh
  refine ⟨hnew, ?_, s.sourceDistinct, s.headStellar_center_saturated rest hfresh, ?_⟩
  · intro source hs
    apply filter_length_one_of_pairwise
    · apply hnew.2.1.imp
      intro τ σ hne hmatch
      have hτ := (sameTetVerticesBool_eq_true_iff τ source).mp hmatch.1
      have hσ := (sameTetVerticesBool_eq_true_iff σ source).mp hmatch.2
      exact hne (fun v => (hτ v).trans (hσ v).symm)
    · exact ⟨source, List.mem_append_left _ hs,
        (sameTetVerticesBool_eq_true_iff source source).mpr (fun _ => Iff.rfl)⟩
  · intro τ hτ hsame
    have hd := s.distinct
    have hnot : s.e ∉ s.targetTet.verts := by
      simp_all [Move41Site.targetTet, Tet.verts, eq_comm]
    change τ ∈ s.sourceTets ++ rest at hτ
    rcases List.mem_append.mp hτ with hs | hr
    · exact hnot ((hsame s.e).mp (s.sourceCenter τ hs))
    · exact (List.pairwise_cons.mp hcore.2.1).1 τ hr (sameTetVertices_symm hsame)

/-- A fresh stellar subdivision of the head gives a certified `1 → 4` step
from the original list-valued closed core. -/
theorem Tet.freshHeadStellar_legalPath
    (τ : Tet) (x : Nat) (hdist : [τ.v0, τ.v1, τ.v2, τ.v3, x].Nodup)
    (rest : List Tet) (hcore : ClosedTriangulationCore { tets := τ :: rest })
    (hfresh : ∀ ρ ∈ rest, x ∉ ρ.verts) :
    StabilizedSequence.LegalPath { tets := τ :: rest }
      ((τ.freshStellarSite x hdist).headStellar rest) := by
  let s := τ.freshStellarSite x hdist
  have hold : ClosedTriangulationCore { tets := s.targetTet :: rest } := by
    simpa [s] using hcore
  have hlegal := s.headStellar_legal rest hold hfresh
  exact StabilizedSequence.LegalPath.move14
    (StabilizedSequence.LegalPath.refl _)
    hlegal.closedCore s hlegal
    (τ.freshHeadStellar_replace_exact x hdist rest)

end Poincare




namespace Poincare

/-- Exact ambient saturation of a realized three-tetrahedron
    edge star supplies genuine Move32 legality, provided
    the opposite triangle is absent. -/
theorem shelling_move32_legal_of_saturated_star
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move32Site)
    (hrealized : s.RealizedIn K)
    (hsaturated :
      ∀ τ ∈ K.tets,
        s.d ∈ τ.verts →
        s.e ∈ τ.verts →
        SameTetVertices τ s.targetTet₀ ∨
        SameTetVertices τ s.targetTet₁ ∨
        SameTetVertices τ s.targetTet₂)
    (habsent : s.SourceFaceAbsent K) :
    s.LegalIn K := by
  classical

  have hfive :=
    hcore.move32Site_distinct s hrealized

  refine ⟨hrealized, ?_, habsent⟩

  rcases hrealized with
    ⟨⟨t0, ht0, hs0⟩,
      ⟨t1, ht1, hs1⟩,
      ⟨t2, ht2, hs2⟩⟩

  let edgeTets :=
    K.tets.filter
      (fun τ =>
        s.d ∈ τ.verts ∧ s.e ∈ τ.verts)

  have h01 : t0 ≠ t1 := by
    intro h
    subst t1
    exact s.targetTet₀_not_same_targetTet₁
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs0) hs1)

  have h02 : t0 ≠ t2 := by
    intro h
    subst t2
    exact s.targetTet₀_not_same_targetTet₂
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs0) hs2)

  have h12 : t1 ≠ t2 := by
    intro h
    subst t2
    exact s.targetTet₁_not_same_targetTet₂
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs1) hs2)

  have hm0 : t0 ∈ edgeTets := by
    simp only [edgeTets, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨ht0,
      (hs0 s.d).2
        (by simp [Move32Site.targetTet₀, Tet.verts]),
      (hs0 s.e).2
        (by simp [Move32Site.targetTet₀, Tet.verts])⟩

  have hm1 : t1 ∈ edgeTets := by
    simp only [edgeTets, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨ht1,
      (hs1 s.d).2
        (by simp [Move32Site.targetTet₁, Tet.verts]),
      (hs1 s.e).2
        (by simp [Move32Site.targetTet₁, Tet.verts])⟩

  have hm2 : t2 ∈ edgeTets := by
    simp only [edgeTets, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨ht2,
      (hs2 s.d).2
        (by simp [Move32Site.targetTet₂, Tet.verts]),
      (hs2 s.e).2
        (by simp [Move32Site.targetTet₂, Tet.verts])⟩

  have hnK : K.tets.Nodup := by
    exact hcore.2.1.imp
      (fun hnot heq =>
        hnot (by
          subst heq
          exact sameTetVertices_refl _))

  have hn : edgeTets.Nodup := by
    dsimp [edgeTets]
    apply List.Nodup.filter
    exact hnK

  have hset :
      edgeTets.toFinset =
        ({t0, t1, t2} : Finset Tet) := by
    ext τ
    simp only [List.mem_toFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hτ
      have hdata :
          τ ∈ K.tets ∧
          s.d ∈ τ.verts ∧
          s.e ∈ τ.verts := by
        simpa only [edgeTets, List.mem_filter,
          decide_eq_true_eq] using hτ
      rcases hsaturated τ hdata.1
        hdata.2.1 hdata.2.2 with h | h | h
      · exact Or.inl
          (hcore.eq_of_mem_of_sameTetVertices
            hdata.1 ht0
            (sameTetVertices_trans h
              (sameTetVertices_symm hs0)))
      · exact Or.inr (Or.inl
          (hcore.eq_of_mem_of_sameTetVertices
            hdata.1 ht1
            (sameTetVertices_trans h
              (sameTetVertices_symm hs1))))
      · exact Or.inr (Or.inr
          (hcore.eq_of_mem_of_sameTetVertices
            hdata.1 ht2
            (sameTetVertices_trans h
              (sameTetVertices_symm hs2))))
    · rintro (rfl | rfl | rfl)
      · exact hm0
      · exact hm1
      · exact hm2

  change edgeTets.length = 3
  calc
    edgeTets.length = edgeTets.toFinset.card :=
      (List.toFinset_card_of_nodup hn).symm
    _ = 3 := by
      rw [hset]
      simp [h01, h02, h12]

end Poincare


namespace Poincare

/-- A realized triangular edge fan in a closed topological
    three-manifold exhausts its ambient edge star.
    Consequently, opposite-face absence suffices for
    genuine 3-to-2 legality. -/
theorem shelling_move32_legal_of_manifold
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (hM :
      TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (s : Move32Site)
    (hrealized : s.RealizedIn K)
    (habsent : s.SourceFaceAbsent K) :
    s.LegalIn K := by
  classical

  have hfive :=
    hcore.move32Site_distinct s hrealized

  apply shelling_move32_legal_of_saturated_star
    hcore s hrealized
  swap
  · exact habsent

  rcases hrealized with
    ⟨⟨t0, ht0, hs0⟩,
      ⟨t1, ht1, hs1⟩,
      ⟨t2, ht2, hs2⟩⟩

  have h01 : t0 ≠ t1 := by
    intro h
    subst t1
    exact s.targetTet₀_not_same_targetTet₁
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs0) hs1)

  have h02 : t0 ≠ t2 := by
    intro h
    subst t2
    exact s.targetTet₀_not_same_targetTet₂
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs0) hs2)

  have h12 : t1 ≠ t2 := by
    intro h
    subst t2
    exact s.targetTet₁_not_same_targetTet₂
      hfive
      (sameTetVertices_trans
        (sameTetVertices_symm hs1) hs2)

  have hde : s.d ≠ s.e := by
    simp at hfive
    aesop

  have hd0 : s.d ∈ t0.verts :=
    (hs0 _).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have he0 : s.e ∈ t0.verts :=
    (hs0 _).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have hd1 : s.d ∈ t1.verts :=
    (hs1 _).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have he1 : s.e ∈ t1.verts :=
    (hs1 _).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have hd2 : s.d ∈ t2.verts :=
    (hs2 _).2 (by simp [Move32Site.targetTet₂, Tet.verts])
  have he2 : s.e ∈ t2.verts :=
    (hs2 _).2 (by simp [Move32Site.targetTet₂, Tet.verts])

  have ha0 : s.a ∈ t0.verts :=
    (hs0 _).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have ha1 : s.a ∈ t1.verts :=
    (hs1 _).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have hb0 : s.b ∈ t0.verts :=
    (hs0 _).2 (by simp [Move32Site.targetTet₀, Tet.verts])
  have hb2 : s.b ∈ t2.verts :=
    (hs2 _).2 (by simp [Move32Site.targetTet₂, Tet.verts])
  have hc1 : s.c ∈ t1.verts :=
    (hs1 _).2 (by simp [Move32Site.targetTet₁, Tet.verts])
  have hc2 : s.c ∈ t2.verts :=
    (hs2 _).2 (by simp [Move32Site.targetTet₂, Tet.verts])

  have closeFace
      (w : Nat)
      (hw : w ≠ s.d)
      (hwe : w ≠ s.e)
      (hlabels : w = s.a ∨ w = s.b ∨ w = s.c)
      {β : Tet}
      (hβ : β ∈ K.tets)
      (hdβ : s.d ∈ β.verts)
      (heβ : s.e ∈ β.verts)
      (hwβ : w ∈ β.verts) :
      β = t0 ∨ β = t1 ∨ β = t2 := by

    have hnd : [s.d, s.e, w].Nodup := by
      simp [hde, hw.symm, hwe.symm]

    rcases hlabels with rfl | rfl | rfl
    · rcases hcore.eq_left_or_eq_right_of_common_face
        hnd ht0 ht1
        ⟨hd0, he0, ha0⟩
        ⟨hd1, he1, ha1⟩
        h01 hβ ⟨hdβ, heβ, hwβ⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hcore.eq_left_or_eq_right_of_common_face
        hnd ht0 ht2
        ⟨hd0, he0, hb0⟩
        ⟨hd2, he2, hb2⟩
        h02 hβ ⟨hdβ, heβ, hwβ⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases hcore.eq_left_or_eq_right_of_common_face
        hnd ht1 ht2
        ⟨hd1, he1, hc1⟩
        ⟨hd2, he2, hc2⟩
        h12 hβ ⟨hdβ, heβ, hwβ⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

  let C : LinkTriangle → Prop :=
    fun σ =>
      ∃ α ∈ K.tets,
        α.linkTriangleAt? s.d = some σ ∧
        (α = t0 ∨ α = t1 ∨ α = t2)

  obtain ⟨σ0, hσ0, hextract0⟩ :=
    exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem
      K s.d t0 ht0 hd0

  have heσ0 : s.e ∈ σ0.verts :=
    (t0.mem_linkTriangleAt?_iff
      s.d s.e σ0 hextract0 hde.symm).2 he0

  have hσ0star : σ0 ∈ vertexLinkStarTriangles K s.d s.e :=
    (mem_vertexLinkStarTriangles_iff
      K s.d s.e σ0).2 ⟨hσ0, heσ0⟩

  have hconnected : VertexLinkStarConnected K s.d s.e :=
    vertexLinkStarConnected_of_topologicalThreeManifold
      K hcore hM ⟨σ0, hσ0, heσ0⟩

  have hC0 : C σ0 :=
    ⟨t0, ht0, hextract0, Or.inl rfl⟩

  have hclosed :
      ∀ {σ ρ},
        VertexLinkStarAdjacent K s.d s.e σ ρ →
        C σ → C ρ := by
    intro σ ρ hadj hCσ

    obtain ⟨α, hα, hExtractα, hcluster⟩ := hCσ

    obtain ⟨hσstar, hρstar, w, hwe, hwσ, hwρ⟩ := hadj

    have hρdata :=
      (mem_vertexLinkStarTriangles_iff
        K s.d s.e ρ).1 hρstar

    obtain ⟨β, hβ, hExtractβ⟩ :=
      (mem_vertexLinkTriangles_iff K s.d ρ).1 hρdata.1

    have hwd : w ≠ s.d := by
      intro hw
      subst w
      exact
        (α.linkTriangleAt?_vertex_not_mem
          s.d σ (hcore.1 α hα) hExtractα) hwσ

    have hwα : w ∈ α.verts :=
      α.linkTriangleAt?_verts_subset
        s.d σ hExtractα w hwσ

    have hwβ : w ∈ β.verts :=
      β.linkTriangleAt?_verts_subset
        s.d ρ hExtractβ w hwρ

    have hdβ : s.d ∈ β.verts := by
      apply (β.linkTriangleAt?_isSome_iff s.d).1
      rw [hExtractβ]
      rfl

    have heβ : s.e ∈ β.verts :=
      β.linkTriangleAt?_verts_subset
        s.d ρ hExtractβ s.e hρdata.2

    have hlabels : w = s.a ∨ w = s.b ∨ w = s.c := by
      rcases hcluster with rfl | rfl | rfl
      · have h := (hs0 w).1 hwα
        simp [Move32Site.targetTet₀, Tet.verts,
          hwd, hwe] at h
        aesop
      · have h := (hs1 w).1 hwα
        simp [Move32Site.targetTet₁, Tet.verts,
          hwd, hwe] at h
        aesop
      · have h := (hs2 w).1 hwα
        simp [Move32Site.targetTet₂, Tet.verts,
          hwd, hwe] at h
        aesop

    exact ⟨β, hβ, hExtractβ,
      closeFace w hwd hwe hlabels hβ hdβ heβ hwβ⟩

  have propagate :
      ∀ {σ ρ : LinkTriangle},
        Relation.ReflTransGen
          (VertexLinkStarAdjacent K s.d s.e) σ ρ →
        C σ → C ρ := by
    intro σ ρ hp
    induction hp with
    | refl => exact id
    | tail _ hadj ih =>
        intro h
        exact hclosed hadj (ih h)

  intro τ hτ hdτ heτ

  obtain ⟨σ, hσ, hExtractτ⟩ :=
    exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem
      K s.d τ hτ hdτ

  have heσ : s.e ∈ σ.verts :=
    (τ.mem_linkTriangleAt?_iff
      s.d s.e σ hExtractτ hde.symm).2 heτ

  have hσstar : σ ∈ vertexLinkStarTriangles K s.d s.e :=
    (mem_vertexLinkStarTriangles_iff
      K s.d s.e σ).2 ⟨hσ, heσ⟩

  have hCσ : C σ :=
    propagate
      (hconnected σ0 hσ0star σ hσstar) hC0

  obtain ⟨β, hβ, hExtractβ, hcluster⟩ := hCσ

  have hτeq :
      ambientTetOfVertexLinkTriangle K s.d ⟨σ, hσ⟩ = τ :=
    hcore.ambientTetOfVertexLinkTriangle_eq
      hσ hτ hExtractτ

  have hβeq :
      ambientTetOfVertexLinkTriangle K s.d ⟨σ, hσ⟩ = β :=
    hcore.ambientTetOfVertexLinkTriangle_eq
      hσ hβ hExtractβ

  have heq : τ = β := hτeq.symm.trans hβeq

  rw [heq]
  rcases hcluster with h | h | h
  · rw [h]
    exact Or.inl hs0
  · rw [h]
    exact Or.inr (Or.inl hs1)
  · rw [h]
    exact Or.inr (Or.inr hs2)

end Poincare



namespace Poincare

/-- In a closed triangulation, two represented
    tetrahedra with an absent opposite edge
    determine a legal 2-to-3 move. -/
theorem shelling_move23_legal_of_realized
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (s : Move23Site)
    (hrealized : s.RealizedIn K)
    (habsent : s.NewEdgeAbsent K) :
    s.LegalIn K := by
  refine ⟨hrealized, ?_, habsent⟩

  have hnd : [s.a, s.b, s.c].Nodup := by
    have h := s.distinct
    simp at h ⊢
    aesop

  obtain ⟨τ, hτ, hs⟩ := hrealized.1

  change
    (K.tets.filter
      (fun ρ =>
        s.a ∈ ρ.verts ∧
        s.b ∈ ρ.verts ∧
        s.c ∈ ρ.verts)).length = 2

  exact hcore.2.2 s.a s.b s.c hnd
    ⟨τ, hτ,
      (hs s.a).2
        (by simp [Move23Site.leftTet, Tet.verts]),
      (hs s.b).2
        (by simp [Move23Site.leftTet, Tet.verts]),
      (hs s.c).2
        (by simp [Move23Site.leftTet, Tet.verts])⟩

end Poincare



namespace Poincare

theorem shelling_move41_legal_of_connectedLink
    {K : Triangulation}
    (hcore : ClosedTriangulationCore K)
    (m : Move41Site)
    {tau₀ tau₁ tau₂ tau₃ : Tet}
    (htau₀K : tau₀ ∈ K.tets)
    (htau₀ : SameTetVertices tau₀ m.sourceTet₀)
    (htau₁K : tau₁ ∈ K.tets)
    (htau₁ : SameTetVertices tau₁ m.sourceTet₁)
    (htau₂K : tau₂ ∈ K.tets)
    (htau₂ : SameTetVertices tau₂ m.sourceTet₂)
    (htau₃K : tau₃ ∈ K.tets)
    (htau₃ : SameTetVertices tau₃ m.sourceTet₃)
    (hconnected : VertexLinkConnected K m.e)
    (habsent : ∀ τ ∈ K.tets,
      ¬ SameTetVertices τ m.targetTet) :
    m.LegalIn K := by
  classical
  have hpairwise :
      m.sourceTets.Pairwise (fun tau sigma => ¬ SameTetVertices tau sigma) := by
    have hd := m.distinct
    simp [Move41Site.sourceTets, Move41Site.sourceTet₀, Move41Site.sourceTet₁,
      Move41Site.sourceTet₂, Move41Site.sourceTet₃] at hd ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h
      have hx := (h m.c).1 (by simp [Tet.verts])
      simp [Tet.verts] at hx
      aesop
    · intro h
      have hx := (h m.b).1 (by simp [Tet.verts])
      simp [Tet.verts] at hx
      aesop
    · intro h
      have hx := (h m.a).1 (by simp [Tet.verts])
      simp [Tet.verts] at hx
      aesop
    · intro h
      have hx := (h m.b).1 (by simp [Tet.verts])
      simp [Tet.verts] at hx
      aesop
    · intro h
      have hx := (h m.a).1 (by simp [Tet.verts])
      simp [Tet.verts] at hx
      aesop
    · intro h
      have hx := (h m.a).1 (by simp [Tet.verts])
      simp [Tet.verts] at hx
      aesop

  have hsourcePair := hpairwise
  simp [Move41Site.sourceTets] at hsourcePair
  have hne {x y u v : Tet}
      (hxy : ¬ SameTetVertices x y)
      (hu : SameTetVertices u x) (hv : SameTetVertices v y) : u ≠ v := by
    intro huv
    subst v
    exact hxy (sameTetVertices_trans (sameTetVertices_symm hu) hv)
  have hnodup : [tau₀, tau₁, tau₂, tau₃].Nodup := by
    simp [hne hsourcePair.1.1 htau₀ htau₁,
      hne hsourcePair.1.2.1 htau₀ htau₂,
      hne hsourcePair.1.2.2 htau₀ htau₃,
      hne hsourcePair.2.1.1 htau₁ htau₂,
      hne hsourcePair.2.1.2 htau₁ htau₃,
      hne hsourcePair.2.2 htau₂ htau₃]

  have hsaturated :=
    m.represented_sourceCluster_saturates_center_of_connectedLink
      hcore htau₀K htau₀ htau₁K htau₁ htau₂K htau₂ htau₃K htau₃
      hnodup hconnected

  have exactOnce (source tau : Tet) (htauK : tau ∈ K.tets)
      (hsame : SameTetVertices tau source) :
      (K.tets.filter (fun rho => sameTetVerticesBool rho source)).length = 1 := by
      have hunique := hcore.existsUnique_sameTetVertices ⟨tau, htauK, hsame⟩
      let L := K.tets.filter (fun rho => sameTetVerticesBool rho source)
      have htauL : tau ∈ L := by
        simp [L, htauK, sameTetVerticesBool_eq_true_iff, hsame]
      have hmem : ∀ rho, rho ∈ L ↔ rho = tau := by
        intro rho
        constructor
        · intro hrho
          have hrho' := (by
            simpa [L, sameTetVerticesBool_eq_true_iff] using hrho :
              rho ∈ K.tets ∧ SameTetVertices rho source)
          exact hunique.unique hrho' ⟨htauK, hsame⟩
        · rintro rfl
          exact htauL
      have hfinset : L.toFinset = {tau} := by
        ext rho
        simp [hmem]
      have hnodupK : K.tets.Nodup := by
        rw [List.nodup_iff_pairwise_ne]
        exact hcore.2.1.imp (fun {x y} hxy heq => by
          subst y
          exact hxy (sameTetVertices_refl x))
      have hnodupL : L.Nodup := hnodupK.filter _
      change L.length = 1
      rw [← List.toFinset_card_of_nodup hnodupL, hfinset]
      simp

  have hsourcesExact :
      ∀ source ∈ m.sourceTets,
        (K.tets.filter (fun tau => sameTetVerticesBool tau source)).length = 1 := by
    intro source hsource
    simp [Move41Site.sourceTets] at hsource
    rcases hsource with rfl | rfl | rfl | rfl
    · exact exactOnce m.sourceTet₀ tau₀ htau₀K htau₀
    · exact exactOnce m.sourceTet₁ tau₁ htau₁K htau₁
    · exact exactOnce m.sourceTet₂ tau₂ htau₂K htau₂
    · exact exactOnce m.sourceTet₃ tau₃ htau₃K htau₃

  exact ⟨hcore, hsourcesExact, hpairwise, hsaturated, habsent⟩

end Poincare



namespace Poincare

/-- Unordered tetrahedron supports of an actual
    ordered-list triangulation. -/
noncomputable def shellingSupports (L : List Tet) :
    Finset (Finset Nat) := by
  classical
  exact L.toFinset.image (fun τ => τ.verts.toFinset)

theorem shelling_sameTetVertices_iff
    (τ σ : Tet) :
    SameTetVertices τ σ ↔
      τ.verts.toFinset = σ.verts.toFinset := by
  constructor
  · intro h
    ext v
    simpa only [List.mem_toFinset] using h v
  · intro h v
    have hh :
        v ∈ τ.verts.toFinset ↔
        v ∈ σ.verts.toFinset := by
      rw [h]
    simpa only [List.mem_toFinset] using hh

/-- Exact erasure in a list without duplicate
    tetrahedron supports. -/
theorem shelling_mem_erase_exact
    (L : List Tet)
    (target τ : Tet)
    (hp : L.Pairwise
      (fun x y => ¬ SameTetVertices x y)) :
    τ ∈ eraseFirstSameTet target L ↔
      τ ∈ L ∧ ¬ SameTetVertices τ target := by
  induction L with
  | nil =>
      simp [eraseFirstSameTet]
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hp

      by_cases h : SameTetVertices x target
      · have hb :=
          (sameTetVerticesBool_eq_true_iff x target).2 h

        have he :
            eraseFirstSameTet target (x :: xs) = xs := by
          simp [eraseFirstSameTet, hb]

        rw [he]
        constructor
        · intro hm
          refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
          intro hs
          exact hx τ hm
            (sameTetVertices_trans h
              (sameTetVertices_symm hs))
        · rintro ⟨hm, hn⟩
          rcases List.mem_cons.mp hm with heq | hm
          · subst τ
            exact False.elim (hn h)
          · exact hm

      · have hb :
            sameTetVerticesBool x target = false := by
          cases hh : sameTetVerticesBool x target with
          | false => rfl
          | true =>
              exact False.elim
                (h ((sameTetVerticesBool_eq_true_iff
                  x target).1 hh))

        have he :
            eraseFirstSameTet target (x :: xs) =
              x :: eraseFirstSameTet target xs := by
          simp [eraseFirstSameTet, hb]

        simp only [he, List.mem_cons, ih hxs]

        constructor
        · rintro (heq | ⟨hm, hn⟩)
          · subst τ
            exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr hm, hn⟩
        · rintro ⟨heq | hm, hn⟩
          · exact Or.inl heq
          · exact Or.inr ⟨hm, hn⟩

/-- Ordered-list erasure becomes exact finite-set
    erasure of the represented support. -/
theorem shellingSupports_erase
    (L : List Tet)
    (target : Tet)
    (hp : L.Pairwise
      (fun x y => ¬ SameTetVertices x y)) :
    shellingSupports (eraseFirstSameTet target L) =
      (shellingSupports L).erase
        target.verts.toFinset := by
  classical
  ext Q

  simp only [shellingSupports, Finset.mem_image,
    List.mem_toFinset, Finset.mem_erase]

  constructor
  · rintro ⟨τ, hm, hQ⟩

    obtain ⟨hm, hn⟩ :=
      (shelling_mem_erase_exact L target τ hp).1 hm

    refine ⟨?_, ⟨τ, hm, hQ⟩⟩

    intro heq

    exact hn
      ((shelling_sameTetVertices_iff τ target).2
        (hQ.trans heq))

  · rintro ⟨hne, τ, hm, hQ⟩

    refine ⟨τ, ?_, hQ⟩

    apply (shelling_mem_erase_exact L target τ hp).2

    refine ⟨hm, ?_⟩

    intro hs
    apply hne

    exact hQ.symm.trans
      ((shelling_sameTetVertices_iff τ target).1 hs)

theorem shellingSupports_cons
    (τ : Tet) (L : List Tet) :
    shellingSupports (τ :: L) =
      insert τ.verts.toFinset (shellingSupports L) := by
  classical
  simp [shellingSupports]

/-- Exact support transition of the actual 2-to-3
    replacement. No assumption of profitability. -/
theorem shellingSupports_move23
    (K : Triangulation)
    (hcore : ClosedTriangulationCore K)
    (s : Move23Site) :
    shellingSupports (s.replace K).tets =
      insert s.newTet₀.verts.toFinset
        (insert s.newTet₁.verts.toFinset
          (insert s.newTet₂.verts.toFinset
            (((shellingSupports K.tets).erase
              s.leftTet.verts.toFinset).erase
                s.rightTet.verts.toFinset))) := by
  have hp := hcore.2.1

  have hp1 := hp.sublist
    (eraseFirstSameTet_sublist s.leftTet K.tets)

  simp only [Move23Site.replace_tets_eq,
    shellingSupports_cons, Move23Site.unchangedTets]

  rw [shellingSupports_erase _ _ hp1,
      shellingSupports_erase _ _ hp]

/-- Exact support transition of the actual 3-to-2
    replacement. -/
theorem shellingSupports_move32
    (K : Triangulation)
    (hcore : ClosedTriangulationCore K)
    (s : Move32Site) :
    shellingSupports (s.replace K).tets =
      insert s.sourceTet₀.verts.toFinset
        (insert s.sourceTet₁.verts.toFinset
          ((((shellingSupports K.tets).erase
            s.targetTet₀.verts.toFinset).erase
              s.targetTet₁.verts.toFinset).erase
                s.targetTet₂.verts.toFinset)) := by
  have hp := hcore.2.1

  have hp1 := hp.sublist
    (eraseFirstSameTet_sublist s.targetTet₀ K.tets)

  have hp2 := hp1.sublist
    (eraseFirstSameTet_sublist s.targetTet₁
      (eraseFirstSameTet s.targetTet₀ K.tets))

  simp only [Move32Site.replace_tets_eq,
    shellingSupports_cons, Move32Site.unchangedTets]

  rw [shellingSupports_erase _ _ hp2,
      shellingSupports_erase _ _ hp1,
      shellingSupports_erase _ _ hp]

/-- Exact support transition of the actual 4-to-1
    replacement. -/
theorem shellingSupports_move41
    (K : Triangulation)
    (hcore : ClosedTriangulationCore K)
    (s : Move41Site) :
    shellingSupports (s.replace K).tets =
      insert s.targetTet.verts.toFinset
        (((((shellingSupports K.tets).erase
          s.sourceTet₀.verts.toFinset).erase
            s.sourceTet₁.verts.toFinset).erase
              s.sourceTet₂.verts.toFinset).erase
                s.sourceTet₃.verts.toFinset) := by
  have hp := hcore.2.1

  have hp1 := hp.sublist
    (eraseFirstSameTet_sublist s.sourceTet₀ K.tets)

  have hp2 := hp1.sublist
    (eraseFirstSameTet_sublist s.sourceTet₁
      (eraseFirstSameTet s.sourceTet₀ K.tets))

  have hp3 := hp2.sublist
    (eraseFirstSameTet_sublist s.sourceTet₂
      (eraseFirstSameTet s.sourceTet₁
        (eraseFirstSameTet s.sourceTet₀ K.tets)))

  simp only [Move41Site.replace,
    shellingSupports_cons, Move41Site.unchangedTets]

  rw [shellingSupports_erase _ _ hp3,
      shellingSupports_erase _ _ hp2,
      shellingSupports_erase _ _ hp1,
      shellingSupports_erase _ _ hp]

end Poincare



namespace Poincare

abbrev ShellingSupportFamily :=
  Finset (Finset Nat)

private theorem shelling_support_mem_iff
    (L : List Tet) (t : Tet) :
    t.verts.toFinset ∈ shellingSupports L ↔
      ∃ u ∈ L, SameTetVertices u t := by
  classical
  simp only [shellingSupports, Finset.mem_image,
    List.mem_toFinset, shelling_sameTetVertices_iff]

private theorem shelling_support_mem_of_mem
    {L : List Tet} {t : Tet}
    (ht : t ∈ L) :
    t.verts.toFinset ∈ shellingSupports L :=
  (shelling_support_mem_iff L t).2
    ⟨t, ht, sameTetVertices_refl t⟩

private theorem shelling_erase_pair
    (R : ShellingSupportFamily)
    (A B : Finset Nat)
    (hA : A ∉ R) (hB : B ∉ R) :
    ((insert A (insert B R)).erase A).erase B = R := by
  ext q
  simp only [Finset.mem_erase, Finset.mem_insert]
  by_cases hq : q ∈ R
  · have ha : q ≠ A := fun h => hA (h ▸ hq)
    have hb : q ≠ B := fun h => hB (h ▸ hq)
    simp [hq, ha, hb]
  · simp only [hq, or_false]
    tauto

private theorem shelling_erase_triple
    (R : ShellingSupportFamily)
    (A B C : Finset Nat)
    (hA : A ∉ R) (hB : B ∉ R)
    (hC : C ∉ R) :
    Finset.erase
      (Finset.erase
        (Finset.erase (insert A (insert B (insert C R))) A)
        B) C = R := by
  ext q
  simp only [Finset.mem_erase, Finset.mem_insert]
  by_cases hq : q ∈ R
  · have ha : q ≠ A := fun h => hA (h ▸ hq)
    have hb : q ≠ B := fun h => hB (h ▸ hq)
    have hc : q ≠ C := fun h => hC (h ▸ hq)
    simp [hq, ha, hb, hc]
  · simp only [hq, or_false]
    tauto

private theorem shelling_erase_quadruple
    (R : ShellingSupportFamily)
    (A B C D : Finset Nat)
    (hA : A ∉ R) (hB : B ∉ R)
    (hC : C ∉ R) (hD : D ∉ R) :
    Finset.erase
      (Finset.erase
        (Finset.erase
          (Finset.erase
            (insert A (insert B (insert C (insert D R)))) A)
          B) C) D = R := by
  ext q
  simp only [Finset.mem_erase, Finset.mem_insert]
  by_cases hq : q ∈ R
  · have ha : q ≠ A := fun h => hA (h ▸ hq)
    have hb : q ≠ B := fun h => hB (h ▸ hq)
    have hc : q ≠ C := fun h => hC (h ▸ hq)
    have hd : q ≠ D := fun h => hD (h ▸ hq)
    simp [hq, ha, hb, hc, hd]
  · simp only [hq, or_false]
    tauto

/--
Explicit admissible shelling attachment normal forms.

R is the unchanged family of tetrahedron supports.
The fixed vertex x is the stellar cone center.

No constructor assumes LegalIn, a LegalPath,
a homeomorphism, or strict descent.
-/
inductive ShellingConeAttachment (x : Nat) :
    ShellingSupportFamily →
    ShellingSupportFamily → Prop where

  | one (s : Move23Site)
      (R : ShellingSupportFamily)
      (center : s.e = x)
      (h0 : s.leftTet.verts.toFinset ∉ R)
      (h1 : s.rightTet.verts.toFinset ∉ R)
      (missing :
        ∀ Q ∈ R, ¬ (s.d ∈ Q ∧ s.e ∈ Q)) :
      ShellingConeAttachment x
        (insert s.leftTet.verts.toFinset
          (insert s.rightTet.verts.toFinset R))
        (insert s.newTet₀.verts.toFinset
          (insert s.newTet₁.verts.toFinset
            (insert s.newTet₂.verts.toFinset R)))

  | two (s : Move32Site)
      (R : ShellingSupportFamily)
      (center : s.c = x)
      (h0 : s.targetTet₀.verts.toFinset ∉ R)
      (h1 : s.targetTet₁.verts.toFinset ∉ R)
      (h2 : s.targetTet₂.verts.toFinset ∉ R)
      (missing :
        ∀ Q ∈ R,
          ¬ (s.a ∈ Q ∧ s.b ∈ Q ∧ s.c ∈ Q)) :
      ShellingConeAttachment x
        (insert s.targetTet₀.verts.toFinset
          (insert s.targetTet₁.verts.toFinset
            (insert s.targetTet₂.verts.toFinset R)))
        (insert s.sourceTet₀.verts.toFinset
          (insert s.sourceTet₁.verts.toFinset R))

  | three (s : Move41Site)
      (R : ShellingSupportFamily)
      (center : s.d = x)
      (h0 : s.sourceTet₀.verts.toFinset ∉ R)
      (h1 : s.sourceTet₁.verts.toFinset ∉ R)
      (h2 : s.sourceTet₂.verts.toFinset ∉ R)
      (h3 : s.sourceTet₃.verts.toFinset ∉ R)
      (missing : s.targetTet.verts.toFinset ∉ R) :
      ShellingConeAttachment x
        (insert s.sourceTet₀.verts.toFinset
          (insert s.sourceTet₁.verts.toFinset
            (insert s.sourceTet₂.verts.toFinset
              (insert s.sourceTet₃.verts.toFinset R))))
        (insert s.targetTet.verts.toFinset R)

/-
Every admissible attachment normal form realizes an actual
legal repository Pachner move with exactly the required
endpoint support family.
-/
set_option maxHeartbeats 2000000 in
theorem shelling_cone_attachment_realizes
    {x : Nat} {S T : ShellingSupportFamily}
    (step : ShellingConeAttachment x S T)
    {K : Triangulation}
    (hK : shellingSupports K.tets = S)
    (hcore : ClosedTriangulationCore K)
    (hM :
      TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K) :
    ∃ L : Triangulation,
      shellingSupports L.tets = T ∧
      StabilizedSequence.LegalPath K L ∧
      ClosedTriangulationCore L := by
  classical

  cases step with

  | one s R center h0 h1 missing =>

    have hreal : s.RealizedIn K := by
      constructor
      · apply (shelling_support_mem_iff K.tets _).1
        rw [hK]
        simp
      · apply (shelling_support_mem_iff K.tets _).1
        rw [hK]
        simp

    have habsent : s.NewEdgeAbsent K := by
      intro τ hτ hp

      have hQ := shelling_support_mem_of_mem hτ
      rw [hK] at hQ
      simp only [Finset.mem_insert] at hQ

      have hd := s.distinct
      simp at hd

      rcases hQ with h | h | h

      · have he := List.mem_toFinset.mpr hp.2
        rw [h] at he
        simp [Move23Site.leftTet, Tet.verts] at he
        aesop

      · have hdτ := List.mem_toFinset.mpr hp.1
        rw [h] at hdτ
        simp [Move23Site.rightTet, Tet.verts] at hdτ
        aesop

      · exact missing _ h
          ⟨List.mem_toFinset.mpr hp.1,
            List.mem_toFinset.mpr hp.2⟩

    have hl :=
      shelling_move23_legal_of_realized
        hcore s hreal habsent

    have hp :
        StabilizedSequence.LegalPath K (s.replace K) :=
      StabilizedSequence.LegalPath.move23
        (StabilizedSequence.LegalPath.refl K)
        hcore s hl

    refine ⟨s.replace K, ?_, hp,
      StabilizedSequence.preserves_closedCore hp hcore⟩

    rw [shellingSupports_move23 K hcore s, hK,
      shelling_erase_pair R _ _ h0 h1]

  | two s R center h0 h1 h2 missing =>

    have hreal : s.RealizedIn K := by
      refine ⟨?_, ?_, ?_⟩
      · apply (shelling_support_mem_iff K.tets _).1
        rw [hK]
        simp
      · apply (shelling_support_mem_iff K.tets _).1
        rw [hK]
        simp
      · apply (shelling_support_mem_iff K.tets _).1
        rw [hK]
        simp

    have habsent : s.SourceFaceAbsent K := by
      intro τ hτ hp

      have hQ := shelling_support_mem_of_mem hτ
      rw [hK] at hQ
      simp only [Finset.mem_insert] at hQ

      have hd := hcore.move32Site_distinct s hreal
      simp at hd

      rcases hQ with h | h | h | h

      · have hc := List.mem_toFinset.mpr hp.2.2
        rw [h] at hc
        simp [Move32Site.targetTet₀, Tet.verts] at hc
        aesop

      · have hb := List.mem_toFinset.mpr hp.2.1
        rw [h] at hb
        simp [Move32Site.targetTet₁, Tet.verts] at hb
        aesop

      · have ha := List.mem_toFinset.mpr hp.1
        rw [h] at ha
        simp [Move32Site.targetTet₂, Tet.verts] at ha
        aesop

      · exact missing _ h
          ⟨List.mem_toFinset.mpr hp.1,
            List.mem_toFinset.mpr hp.2.1,
            List.mem_toFinset.mpr hp.2.2⟩

    have hl :=
      shelling_move32_legal_of_manifold
        hcore hM s hreal habsent

    have hp :
        StabilizedSequence.LegalPath K (s.replace K) :=
      StabilizedSequence.LegalPath.move32
        (StabilizedSequence.LegalPath.refl K)
        hcore s hl

    refine ⟨s.replace K, ?_, hp,
      StabilizedSequence.preserves_closedCore hp hcore⟩

    rw [shellingSupports_move32 K hcore s, hK,
      shelling_erase_triple R _ _ _ h0 h1 h2]

  | three s R center h0 h1 h2 h3 missing =>

    have hreal0 :
        ∃ τ ∈ K.tets, SameTetVertices τ s.sourceTet₀ := by
      apply (shelling_support_mem_iff K.tets _).1
      rw [hK]
      simp

    have hreal1 :
        ∃ τ ∈ K.tets, SameTetVertices τ s.sourceTet₁ := by
      apply (shelling_support_mem_iff K.tets _).1
      rw [hK]
      simp

    have hreal2 :
        ∃ τ ∈ K.tets, SameTetVertices τ s.sourceTet₂ := by
      apply (shelling_support_mem_iff K.tets _).1
      rw [hK]
      simp

    have hreal3 :
        ∃ τ ∈ K.tets, SameTetVertices τ s.sourceTet₃ := by
      apply (shelling_support_mem_iff K.tets _).1
      rw [hK]
      simp

    obtain ⟨t0, ht0, hs0⟩ := hreal0
    obtain ⟨t1, ht1, hs1⟩ := hreal1
    obtain ⟨t2, ht2, hs2⟩ := hreal2
    obtain ⟨t3, ht3, hs3⟩ := hreal3

    have hv : s.e ∈ vertexSupport K := by
      apply (mem_vertexSupport_iff K s.e).2
      simp only [allVerts, List.mem_flatMap]
      exact ⟨t0, ht0, (hs0 s.e).2
        (by simp [Move41Site.sourceTet₀, Tet.verts])⟩

    have hc :=
      vertexLinkConnected_of_topologicalThreeManifold
        K hcore hM hv

    have habsent :
        ∀ τ ∈ K.tets, ¬ SameTetVertices τ s.targetTet := by
      intro τ hτ hs

      have hQ := shelling_support_mem_of_mem hτ
      have hEq := (shelling_sameTetVertices_iff
        τ s.targetTet).1 hs

      rw [hK, hEq] at hQ
      simp only [Finset.mem_insert] at hQ

      have hd := s.distinct
      simp at hd

      have hn : s.e ∉ s.targetTet.verts.toFinset := by
        simp [Move41Site.targetTet, Tet.verts]
        aesop

      rcases hQ with h | h | h | h | h

      · apply hn
        rw [h]
        simp [Move41Site.sourceTet₀, Tet.verts]

      · apply hn
        rw [h]
        simp [Move41Site.sourceTet₁, Tet.verts]

      · apply hn
        rw [h]
        simp [Move41Site.sourceTet₂, Tet.verts]

      · apply hn
        rw [h]
        simp [Move41Site.sourceTet₃, Tet.verts]

      · exact missing h

    have hl :=
      shelling_move41_legal_of_connectedLink
        hcore s ht0 hs0 ht1 hs1 ht2 hs2 ht3 hs3 hc habsent

    have hp :
        StabilizedSequence.LegalPath K (s.replace K) :=
      StabilizedSequence.LegalPath.move41
        (StabilizedSequence.LegalPath.refl K)
        hcore s hl

    refine ⟨s.replace K, ?_, hp,
      StabilizedSequence.preserves_closedCore hp hcore⟩

    rw [shellingSupports_move41 K hcore s, hK,
      shelling_erase_quadruple R _ _ _ _ h0 h1 h2 h3]

/-- A finite combinatorial sweep, with no assumed Pachner path. -/
inductive ShellingConeSweep (x : Nat) :
    ShellingSupportFamily →
    ShellingSupportFamily → Prop where
  | refl (S : ShellingSupportFamily) :
      ShellingConeSweep x S S
  | snoc {S T U : ShellingSupportFamily}
      (priorSweep : ShellingConeSweep x S T)
      (next : ShellingConeAttachment x T U) :
      ShellingConeSweep x S U

/--
Full induction over an explicitly admissible shelling sweep.

The manifold hypothesis is transported through the
already established carrier homeomorphism at every step.
-/
theorem shelling_cone_sweep_realizes
    {x : Nat} {S T : ShellingSupportFamily}
    (sweep : ShellingConeSweep x S T) :
    ∀ K : Triangulation,
      shellingSupports K.tets = S →
      ClosedTriangulationCore K →
      TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K →
      ∃ L : Triangulation,
        shellingSupports L.tets = T ∧
        StabilizedSequence.LegalPath K L ∧
        ClosedTriangulationCore L := by

  induction sweep with

  | refl =>
    intro K hK hcore hM
    exact ⟨K, hK,
      StabilizedSequence.LegalPath.refl K,
      hcore⟩

  | snoc priorSweep next ih =>
    intro K hK hcore hM

    obtain ⟨L, hL, hp, hcL⟩ :=
      ih K hK hcore hM

    obtain ⟨e⟩ :=
      StabilizedSequence.preserves_carrier hp

    have hmL :=
      triangulationRealizationIsClosedConnectedTopologicalThreeManifold_of_homeomorph
        e hM

    obtain ⟨M, hSupport, hstep, hcM⟩ :=
      shelling_cone_attachment_realizes
        next hL hcL hmL

    exact ⟨M, hSupport,
      StabilizedSequence.trans hp hstep,
      hcM⟩

/--
Fresh initial stellar insertion followed by the entire
explicit admissible shelling sweep.
-/
theorem fresh_head_shelling_sweep_realizes
    (τ : Tet) (x : Nat)
    (hdist : [τ.v0, τ.v1, τ.v2, τ.v3, x].Nodup)
    (rest : List Tet)
    (hcore :
      ClosedTriangulationCore
        ({tets := τ :: rest} : Triangulation))
    (hfresh : ∀ ρ ∈ rest, x ∉ ρ.verts)
    (hM :
      TriangulationRealizationIsClosedConnectedTopologicalThreeManifold
        ({tets := τ :: rest} : Triangulation))
    (T : ShellingSupportFamily)
    (sweep :
      ShellingConeSweep x
        (shellingSupports
          ((τ.freshStellarSite x hdist).headStellar rest).tets)
        T) :
    ∃ L : Triangulation,
      shellingSupports L.tets = T ∧
      ClosedTriangulationCore L ∧
      StabilizedSequence.LegalPath
        ({tets := τ :: rest} : Triangulation) L ∧
      Nonempty
        (triangulationTopologicalGeometricCarrier
          ({tets := τ :: rest} : Triangulation) ≃ₜ
            triangulationTopologicalGeometricCarrier L) := by

  let K0 := (τ.freshStellarSite x hdist).headStellar rest

  have hp :
      StabilizedSequence.LegalPath
        ({tets := τ :: rest} : Triangulation) K0 :=
    τ.freshHeadStellar_legalPath
      x hdist rest hcore hfresh

  have hc0 :=
    StabilizedSequence.preserves_closedCore hp hcore

  obtain ⟨e⟩ :=
    StabilizedSequence.preserves_carrier hp

  have hm0 :=
    triangulationRealizationIsClosedConnectedTopologicalThreeManifold_of_homeomorph
      e hM

  obtain ⟨L, hSupport, hs, hcL⟩ :=
    shelling_cone_sweep_realizes
      sweep K0 rfl hc0 hm0

  have hfull := StabilizedSequence.trans hp hs

  exact ⟨L, hSupport, hcL, hfull,
    StabilizedSequence.preserves_carrier hfull⟩

end Poincare


namespace Poincare

/-- The full simplicial intersection condition,
    restricted to its necessary forward implication.

    Every simplex of the incoming tetrahedron that
    occurs in the processed prefix lies in one of
    the designated shared triangular faces. -/
def ShellingPrefixIntersection
    (P : ShellingSupportFamily)
    (τ : Finset Nat)
    (A : ShellingSupportFamily) : Prop :=
  ∀ F : Finset Nat,
    F ⊆ τ →
    (∃ p ∈ P, F ⊆ p) →
    ∃ f ∈ A, F ⊆ f

/-- Every remaining tetrahedron containing the fresh
    cone vertex has its opposite face in the
    simplicial complex generated by the prefix. -/
def ShellingConeProvenance
    (x : Nat)
    (P R : ShellingSupportFamily) : Prop :=
  ∀ Q ∈ R,
    x ∈ Q →
    ∃ p ∈ P, Q.erase x ⊆ p

/-- The fundamental missing-simplex argument.

    A simplex of the incoming tetrahedron not
    contained in any shared face cannot occur
    together with the cone vertex in the remainder. -/
theorem shelling_full_intersection_absence
    {P R A : ShellingSupportFamily}
    {τ F : Finset Nat}
    {x : Nat}
    (hfull : ShellingPrefixIntersection P τ A)
    (hprov : ShellingConeProvenance x P R)
    (hF : F ⊆ τ)
    (hxF : x ∉ F)
    (hnotShared : ∀ f ∈ A, ¬ F ⊆ f) :
    ∀ Q ∈ R, x ∈ Q → ¬ F ⊆ Q := by
  intro Q hQ hxQ hsub

  obtain ⟨p, hp, hcontain⟩ :=
    hprov Q hQ hxQ

  have hprefix : F ⊆ p := by
    intro v hv
    apply hcontain
    apply Finset.mem_erase.mpr
    refine ⟨?_, hsub hv⟩
    intro heq
    exact hxF (heq ▸ hv)

  obtain ⟨f, hf, hsubf⟩ :=
    hfull F hF ⟨p, hp, hprefix⟩

  exact hnotShared f hf hsubf

/-- One-face shelling: the missing opposite vertex
    cannot occur in the processed prefix. -/
theorem shelling_one_of_full_intersection
    (s : Move23Site)
    (P R : ShellingSupportFamily)
    (hfull :
      ShellingPrefixIntersection P
        s.leftTet.verts.toFinset
        ({{s.a, s.b, s.c}} : ShellingSupportFamily))
    (hprov : ShellingConeProvenance s.e P R)
    (h0 : s.leftTet.verts.toFinset ∉ R)
    (h1 : s.rightTet.verts.toFinset ∉ R) :
    ShellingConeAttachment s.e
      (insert s.leftTet.verts.toFinset
        (insert s.rightTet.verts.toFinset R))
      (insert s.newTet₀.verts.toFinset
        (insert s.newTet₁.verts.toFinset
          (insert s.newTet₂.verts.toFinset R))) := by

  have hd := s.distinct
  simp at hd

  have hblock :
      ∀ Q ∈ R, s.e ∈ Q →
        ¬ ({s.d} : Finset Nat) ⊆ Q := by

    apply shelling_full_intersection_absence
      hfull hprov

    · intro v hv
      simp only [Finset.mem_singleton] at hv
      subst v
      simp [Move23Site.leftTet, Tet.verts]

    · simp <;> aesop

    · intro f hf hsub
      simp only [Finset.mem_singleton] at hf
      subst f

      have h := hsub
        (show s.d ∈ ({s.d} : Finset Nat) by simp)

      simp at h <;> aesop

  apply ShellingConeAttachment.one s R rfl h0 h1

  intro Q hQ h
  exact hblock Q hQ h.2 (by simpa using h.1)

/-- Two-face shelling: the edge opposite the
    shared-face intersection cannot already occur
    in a cone tetrahedron. -/
theorem shelling_two_of_full_intersection
    (s : Move32Site)
    (P R : ShellingSupportFamily)
    (hdist : [s.a, s.b, s.c, s.d, s.e].Nodup)
    (hfull :
      ShellingPrefixIntersection P
        s.targetTet₀.verts.toFinset
        ({{s.a, s.d, s.e},
          {s.b, s.d, s.e}} : ShellingSupportFamily))
    (hprov : ShellingConeProvenance s.c P R)
    (h0 : s.targetTet₀.verts.toFinset ∉ R)
    (h1 : s.targetTet₁.verts.toFinset ∉ R)
    (h2 : s.targetTet₂.verts.toFinset ∉ R) :
    ShellingConeAttachment s.c
      (insert s.targetTet₀.verts.toFinset
        (insert s.targetTet₁.verts.toFinset
          (insert s.targetTet₂.verts.toFinset R)))
      (insert s.sourceTet₀.verts.toFinset
        (insert s.sourceTet₁.verts.toFinset R)) := by

  have hd := hdist
  simp at hd

  have hblock :
      ∀ Q ∈ R, s.c ∈ Q →
        ¬ ({s.a, s.b} : Finset Nat) ⊆ Q := by

    apply shelling_full_intersection_absence
      hfull hprov

    · intro v hv
      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hv

      rcases hv with rfl | rfl <;>
        simp [Move32Site.targetTet₀, Tet.verts]

    · simp <;> aesop

    · intro f hf hsub

      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hf

      rcases hf with rfl | rfl

      · have h := hsub
          (show s.b ∈ ({s.a, s.b} : Finset Nat) by simp)
        simp at h <;> aesop

      · have h := hsub
          (show s.a ∈ ({s.a, s.b} : Finset Nat) by simp)
        simp at h <;> aesop

  apply ShellingConeAttachment.two
    s R rfl h0 h1 h2

  intro Q hQ h

  apply hblock Q hQ h.2.2

  intro v hv

  simp only [Finset.mem_insert,
    Finset.mem_singleton] at hv

  rcases hv with rfl | rfl
  · exact h.1
  · exact h.2.1

/-- Three-face shelling: the opposite triangle
    cannot already occur in the processed prefix,
    so its cone tetrahedron is absent. -/
theorem shelling_three_of_full_intersection
    (s : Move41Site)
    (P R : ShellingSupportFamily)
    (hfull :
      ShellingPrefixIntersection P
        s.sourceTet₀.verts.toFinset
        ({{s.a, s.b, s.e},
          {s.a, s.c, s.e},
          {s.b, s.c, s.e}} : ShellingSupportFamily))
    (hprov : ShellingConeProvenance s.d P R)
    (h0 : s.sourceTet₀.verts.toFinset ∉ R)
    (h1 : s.sourceTet₁.verts.toFinset ∉ R)
    (h2 : s.sourceTet₂.verts.toFinset ∉ R)
    (h3 : s.sourceTet₃.verts.toFinset ∉ R) :
    ShellingConeAttachment s.d
      (insert s.sourceTet₀.verts.toFinset
        (insert s.sourceTet₁.verts.toFinset
          (insert s.sourceTet₂.verts.toFinset
            (insert s.sourceTet₃.verts.toFinset R))))
      (insert s.targetTet.verts.toFinset R) := by

  have hd := s.distinct
  simp at hd

  have hblock :
      ∀ Q ∈ R, s.d ∈ Q →
        ¬ ({s.a, s.b, s.c} : Finset Nat) ⊆ Q := by

    apply shelling_full_intersection_absence
      hfull hprov

    · intro v hv

      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hv

      rcases hv with rfl | rfl | rfl <;>
        simp [Move41Site.sourceTet₀, Tet.verts]

    · simp <;> aesop

    · intro f hf hsub

      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hf

      rcases hf with rfl | rfl | rfl

      · have h := hsub
          (show s.c ∈
            ({s.a, s.b, s.c} : Finset Nat) by simp)
        simp at h <;> aesop

      · have h := hsub
          (show s.b ∈
            ({s.a, s.b, s.c} : Finset Nat) by simp)
        simp at h <;> aesop

      · have h := hsub
          (show s.a ∈
            ({s.a, s.b, s.c} : Finset Nat) by simp)
        simp at h <;> aesop

  apply ShellingConeAttachment.three
    s R rfl h0 h1 h2 h3

  intro hQ

  apply hblock s.targetTet.verts.toFinset hQ

  · simp [Move41Site.targetTet, Tet.verts]

  · intro v hv

    simp only [Finset.mem_insert,
      Finset.mem_singleton] at hv

    rcases hv with rfl | rfl | rfl <;>
      simp [Move41Site.targetTet, Tet.verts]

end Poincare


namespace Poincare

structure ShellingBoundaryState where
  processed : ShellingSupportFamily
  remaining : ShellingSupportFamily
  boundary : ShellingSupportFamily

def ShellingBoundaryState.supports
    (S : ShellingBoundaryState) (x : Nat) :
    ShellingSupportFamily :=
  S.remaining ∪ S.boundary.image (fun f => insert x f)

def ShellingBoundaryInvariant
    (x : Nat) (S : ShellingBoundaryState) : Prop :=
  (∀ Q ∈ S.remaining, x ∉ Q) ∧
  (∀ f ∈ S.boundary, x ∉ f) ∧
  (∀ f ∈ S.boundary,
    ∃ p ∈ S.processed, f ⊆ p)

/-- The three exact boundary updates of an incoming
    tetrahedron, before any Pachner legality conclusion. -/
inductive ShellingBoundaryKind :
    Nat → Finset Nat →
    ShellingSupportFamily →
    ShellingSupportFamily → Prop where

  | one (s : Move23Site) :
      ShellingBoundaryKind s.e
        s.leftTet.verts.toFinset
        {{s.a, s.b, s.c}}
        {{s.a, s.b, s.d},
          {s.a, s.c, s.d},
          {s.b, s.c, s.d}}

  | two (s : Move32Site)
      (hd : [s.a, s.b, s.c, s.d, s.e].Nodup) :
      ShellingBoundaryKind s.c
        s.targetTet₀.verts.toFinset
        {{s.a, s.d, s.e},
          {s.b, s.d, s.e}}
        {{s.a, s.b, s.d},
          {s.a, s.b, s.e}}

  | three (s : Move41Site) :
      ShellingBoundaryKind s.d
        s.sourceTet₀.verts.toFinset
        {{s.a, s.b, s.e},
          {s.a, s.c, s.e},
          {s.b, s.c, s.e}}
        {{s.a, s.b, s.c}}

theorem ShellingBoundaryKind.newFaces_subset
    {x : Nat} {τ : Finset Nat}
    {A N : ShellingSupportFamily}
    (h : ShellingBoundaryKind x τ A N) :
    ∀ f ∈ N, f ⊆ τ := by
  cases h with
  | one s =>
      intro f hf v hv
      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;>
        simp [Move23Site.leftTet, Tet.verts] at hv ⊢ <;>
        tauto
  | two s hd =>
      intro f hf v hv
      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;>
        simp [Move32Site.targetTet₀, Tet.verts] at hv ⊢ <;>
        tauto
  | three s =>
      intro f hf v hv
      simp only [Finset.mem_singleton] at hf
      subst f
      simp [Move41Site.sourceTet₀, Tet.verts] at hv ⊢
      tauto

structure ShellingBoundaryStep
    (x : Nat) (S : ShellingBoundaryState) where
  incoming : Finset Nat
  shared : ShellingSupportFamily
  exposed : ShellingSupportFamily
  kind : ShellingBoundaryKind x incoming shared exposed
  incoming_mem : incoming ∈ S.remaining
  shared_mem : shared ⊆ S.boundary
  full :
    ShellingPrefixIntersection
      S.processed incoming shared

def ShellingBoundaryStep.advance
    {x : Nat} {S : ShellingBoundaryState}
    (step : ShellingBoundaryStep x S) :
    ShellingBoundaryState :=
  ⟨insert step.incoming S.processed,
    S.remaining.erase step.incoming,
    (S.boundary \ step.shared) ∪ step.exposed⟩

/-- Provenance and freshness are preserved by
    the actual shelling boundary update. -/
theorem ShellingBoundaryStep.preserves_invariant
    {x : Nat} {S : ShellingBoundaryState}
    (step : ShellingBoundaryStep x S)
    (h : ShellingBoundaryInvariant x S) :
    ShellingBoundaryInvariant x step.advance := by

  rcases h with ⟨hU, hB, hP⟩
  refine ⟨?_, ?_, ?_⟩

  · intro Q hQ
    exact hU Q (Finset.mem_erase.mp hQ).2

  · intro f hf
    change f ∈
      (S.boundary \ step.shared) ∪ step.exposed at hf

    rcases Finset.mem_union.mp hf with hf | hf

    · exact hB f (Finset.mem_sdiff.mp hf).1

    · intro hx
      exact hU step.incoming step.incoming_mem
        (step.kind.newFaces_subset f hf hx)

  · intro f hf
    change f ∈
      (S.boundary \ step.shared) ∪ step.exposed at hf

    rcases Finset.mem_union.mp hf with hf | hf

    · obtain ⟨p, hp, hsub⟩ :=
        hP f (Finset.mem_sdiff.mp hf).1

      exact ⟨p, Finset.mem_insert_of_mem hp, hsub⟩

    · exact ⟨step.incoming, by simp [advance],
        step.kind.newFaces_subset f hf⟩

/-- The remainder consists of the unprocessed
    tetrahedra and retained cone boundary. -/
private def boundaryRemainder
    (x : Nat) (S : ShellingBoundaryState)
    (τ : Finset Nat) (A : ShellingSupportFamily) :
    ShellingSupportFamily :=
  S.remaining.erase τ ∪
    (S.boundary \ A).image (fun f => insert x f)

private theorem boundary_partition
    (x : Nat) (S : ShellingBoundaryState)
    (τ : Finset Nat) (A : ShellingSupportFamily)
    (hτ : τ ∈ S.remaining)
    (hA : A ⊆ S.boundary) :
    S.supports x =
      insert τ
        (A.image (fun f => insert x f) ∪
          boundaryRemainder x S τ A) := by

  have hB : A ∪ (S.boundary \ A) = S.boundary := by
    ext f
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hf | hf)
      · exact hA hf
      · exact hf.1
    · intro hf
      by_cases ha : f ∈ A
      · exact Or.inl ha
      · exact Or.inr ⟨hf, ha⟩

  unfold ShellingBoundaryState.supports boundaryRemainder

  calc
    _ = insert τ (S.remaining.erase τ) ∪
        (A ∪ (S.boundary \ A)).image
          (fun f => insert x f) := by
      rw [Finset.insert_erase hτ, hB]
    _ = _ := by
      rw [Finset.image_union]
      ext Q
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

private theorem boundary_advance_supports
    {x : Nat} {S : ShellingBoundaryState}
    (step : ShellingBoundaryStep x S) :
    step.advance.supports x =
      step.exposed.image (fun f => insert x f) ∪
        boundaryRemainder x S step.incoming step.shared := by
  unfold ShellingBoundaryStep.advance
    ShellingBoundaryState.supports boundaryRemainder
  rw [Finset.image_union]
  ext Q
  simp only [Finset.mem_union]
  tauto

private theorem boundary_remainder_provenance
    (x : Nat) (S : ShellingBoundaryState)
    (τ : Finset Nat) (A : ShellingSupportFamily)
    (h : ShellingBoundaryInvariant x S) :
    ShellingConeProvenance x S.processed
      (boundaryRemainder x S τ A) := by

  intro Q hQ hxQ
  rcases h with ⟨hU, hB, hP⟩
  rcases Finset.mem_union.mp hQ with hQ | hQ

  · exact False.elim
      (hU Q (Finset.mem_erase.mp hQ).2 hxQ)

  · obtain ⟨f, hf, heq⟩ :=
      Finset.mem_image.mp hQ

    obtain ⟨p, hp, hsub⟩ :=
      hP f (Finset.mem_sdiff.mp hf).1

    refine ⟨p, hp, ?_⟩
    intro v hv

    have hv' := Finset.mem_erase.mp hv
    have hm : v ∈ insert x f := by
      rw [heq]
      exact hv'.2

    rcases Finset.mem_insert.mp hm with he | hm
    · exact False.elim (hv'.1 he)
    · exact hsub hm

private theorem boundary_incoming_not_remainder
    (x : Nat) (S : ShellingBoundaryState)
    (τ : Finset Nat) (A : ShellingSupportFamily)
    (hτ : τ ∈ S.remaining)
    (h : ShellingBoundaryInvariant x S) :
    τ ∉ boundaryRemainder x S τ A := by

  intro hm
  rcases Finset.mem_union.mp hm with hm | hm

  · exact (Finset.mem_erase.mp hm).1 rfl

  · obtain ⟨f, hf, heq⟩ :=
      Finset.mem_image.mp hm

    apply h.1 τ hτ
    rw [← heq]
    simp

private theorem boundary_shared_not_remainder
    (x : Nat) (S : ShellingBoundaryState)
    (τ : Finset Nat) (A : ShellingSupportFamily)
    (hA : A ⊆ S.boundary)
    (h : ShellingBoundaryInvariant x S)
    (f : Finset Nat) (hf : f ∈ A) :
    insert x f ∉ boundaryRemainder x S τ A := by

  intro hm
  rcases Finset.mem_union.mp hm with hm | hm

  · exact h.1 _ (Finset.mem_erase.mp hm).2 (by simp)

  · obtain ⟨g, hg, heq⟩ :=
      Finset.mem_image.mp hm

    have hg' := Finset.mem_sdiff.mp hg
    have hxf := h.2.1 f (hA hf)
    have hxg := h.2.1 g hg'.1

    have hgf : g = f := by
      ext v
      by_cases hv : v = x
      · subst v
        simp [hxf, hxg]
      · have hh :
            v ∈ insert x g ↔ v ∈ insert x f := by
          rw [heq]
        simpa [hv] using hh

    apply hg'.2
    rw [hgf]
    exact hf

set_option maxHeartbeats 4000000 in
/-- A full-intersection boundary step supplies
    the already verified admissible attachment. -/
theorem shelling_boundary_kind_attachment
    {x : Nat} {τ : Finset Nat}
    {A N : ShellingSupportFamily}
    (kind : ShellingBoundaryKind x τ A N)
    (S : ShellingBoundaryState)
    (hτ : τ ∈ S.remaining)
    (hA : A ⊆ S.boundary)
    (hfull : ShellingPrefixIntersection S.processed τ A)
    (hinv : ShellingBoundaryInvariant x S) :
    ShellingConeAttachment x (S.supports x)
      ((S.remaining.erase τ) ∪
        ((S.boundary \ A) ∪ N).image
          (fun f => insert x f)) := by

  let R := boundaryRemainder x S τ A

  have hp := boundary_partition x S τ A hτ hA
  have hprov := boundary_remainder_provenance x S τ A hinv
  have h0 := boundary_incoming_not_remainder x S τ A hτ hinv

  have hcone :
      ∀ f ∈ A, insert x f ∉ R :=
    boundary_shared_not_remainder x S τ A hA hinv

  have hn :
      (S.remaining.erase τ) ∪
        ((S.boundary \ A) ∪ N).image
          (fun f => insert x f) =
      N.image (fun f => insert x f) ∪ R := by
    unfold R boundaryRemainder
    rw [Finset.image_union]
    ext Q
    simp only [Finset.mem_union]
    tauto

  rw [hp, hn]

  cases kind with

  | one s =>

    have c1 :
        insert s.e ({s.a,s.b,s.c} : Finset Nat) =
          s.rightTet.verts.toFinset := by
      ext v
      simp [Move23Site.rightTet, Tet.verts] <;> tauto

    have n0 :
        insert s.e ({s.a,s.b,s.d} : Finset Nat) =
          s.newTet₀.verts.toFinset := by
      ext v
      simp [Move23Site.newTet₀, Tet.verts] <;> tauto

    have n1 :
        insert s.e ({s.a,s.c,s.d} : Finset Nat) =
          s.newTet₁.verts.toFinset := by
      ext v
      simp [Move23Site.newTet₁, Tet.verts] <;> tauto

    have n2 :
        insert s.e ({s.b,s.c,s.d} : Finset Nat) =
          s.newTet₂.verts.toFinset := by
      ext v
      simp [Move23Site.newTet₂, Tet.verts] <;> tauto

    have h1 : s.rightTet.verts.toFinset ∉ R := by
      rw [← c1]
      exact hcone _ (by simp)

    have hs :=
      shelling_one_of_full_intersection s S.processed R
        hfull hprov h0 h1

    convert hs using 1 <;>
      ext Q <;>
      simp [Finset.image_insert, Finset.image_singleton,
        c1, n0, n1, n2] <;> tauto

  | two s hd =>

    have c1 :
        insert s.c ({s.a,s.d,s.e} : Finset Nat) =
          s.targetTet₁.verts.toFinset := by
      ext v
      simp [Move32Site.targetTet₁, Tet.verts] <;> tauto

    have c2 :
        insert s.c ({s.b,s.d,s.e} : Finset Nat) =
          s.targetTet₂.verts.toFinset := by
      ext v
      simp [Move32Site.targetTet₂, Tet.verts] <;> tauto

    have n0 :
        insert s.c ({s.a,s.b,s.d} : Finset Nat) =
          s.sourceTet₀.verts.toFinset := by
      ext v
      simp [Move32Site.sourceTet₀, Tet.verts] <;> tauto

    have n1 :
        insert s.c ({s.a,s.b,s.e} : Finset Nat) =
          s.sourceTet₁.verts.toFinset := by
      ext v
      simp [Move32Site.sourceTet₁, Tet.verts] <;> tauto

    have h1 : s.targetTet₁.verts.toFinset ∉ R := by
      rw [← c1]
      exact hcone _ (by simp)

    have h2 : s.targetTet₂.verts.toFinset ∉ R := by
      rw [← c2]
      exact hcone _ (by simp)

    have hs :=
      shelling_two_of_full_intersection
        s S.processed R hd hfull hprov h0 h1 h2

    convert hs using 1 <;>
      ext Q <;>
      simp [Finset.image_insert, Finset.image_singleton,
        c1, c2, n0, n1] <;> tauto

  | three s =>

    have c1 :
        insert s.d ({s.a,s.b,s.e} : Finset Nat) =
          s.sourceTet₁.verts.toFinset := by
      ext v
      simp [Move41Site.sourceTet₁, Tet.verts] <;> tauto

    have c2 :
        insert s.d ({s.a,s.c,s.e} : Finset Nat) =
          s.sourceTet₂.verts.toFinset := by
      ext v
      simp [Move41Site.sourceTet₂, Tet.verts] <;> tauto

    have c3 :
        insert s.d ({s.b,s.c,s.e} : Finset Nat) =
          s.sourceTet₃.verts.toFinset := by
      ext v
      simp [Move41Site.sourceTet₃, Tet.verts] <;> tauto

    have n0 :
        insert s.d ({s.a,s.b,s.c} : Finset Nat) =
          s.targetTet.verts.toFinset := by
      ext v
      simp [Move41Site.targetTet, Tet.verts] <;> tauto

    have h1 : s.sourceTet₁.verts.toFinset ∉ R := by
      rw [← c1]
      exact hcone _ (by simp)

    have h2 : s.sourceTet₂.verts.toFinset ∉ R := by
      rw [← c2]
      exact hcone _ (by simp)

    have h3 : s.sourceTet₃.verts.toFinset ∉ R := by
      rw [← c3]
      exact hcone _ (by simp)

    have hs :=
      shelling_three_of_full_intersection
        s S.processed R hfull hprov h0 h1 h2 h3

    convert hs using 1 <;>
      ext Q <;>
      simp [Finset.image_insert, Finset.image_singleton,
        c1, c2, c3, n0] <;> tauto

inductive ShellingBoundaryRun
    (x : Nat) (start : ShellingBoundaryState) :
    ShellingBoundaryState → Prop where

  | refl : ShellingBoundaryRun x start start

  | snoc {S : ShellingBoundaryState}
      (prior : ShellingBoundaryRun x start S)
      (step : ShellingBoundaryStep x S) :
      ShellingBoundaryRun x start step.advance

/-- One induction proves both provenance and
    admissible sweep realization. -/
theorem shelling_boundary_run_realizes
    {x : Nat}
    {S T : ShellingBoundaryState}
    (run : ShellingBoundaryRun x S T)
    (hinv : ShellingBoundaryInvariant x S) :
    ShellingBoundaryInvariant x T ∧
      ShellingConeSweep x
        (S.supports x) (T.supports x) := by

  induction run with

  | refl =>
      exact ⟨hinv, ShellingConeSweep.refl _⟩

  | snoc prior step ih =>
      obtain ⟨hcurrent, hsweep⟩ := ih

      have ha :=
        shelling_boundary_kind_attachment
          step.kind _
          step.incoming_mem
          step.shared_mem
          step.full hcurrent

      exact ⟨step.preserves_invariant hcurrent,
        ShellingConeSweep.snoc hsweep ha⟩

def shellingInitialFaces
    (τ : Tet) : ShellingSupportFamily :=
  {{τ.v0, τ.v1, τ.v2},
    {τ.v0, τ.v1, τ.v3},
    {τ.v0, τ.v2, τ.v3},
    {τ.v1, τ.v2, τ.v3}}

noncomputable def shellingInitialState
    (τ : Tet) (rest : List Tet) :
    ShellingBoundaryState :=
  ⟨{τ.verts.toFinset},
    shellingSupports rest,
    shellingInitialFaces τ⟩

theorem shelling_initial_invariant
    (τ : Tet) (x : Nat) (rest : List Tet)
    (hd : [τ.v0,τ.v1,τ.v2,τ.v3,x].Nodup)
    (hfresh : ∀ ρ ∈ rest, x ∉ ρ.verts) :
    ShellingBoundaryInvariant x
      (shellingInitialState τ rest) := by

  classical

  have hsub :
      ∀ f ∈ shellingInitialFaces τ,
        f ⊆ τ.verts.toFinset := by
    intro f hf v hv
    simp only [shellingInitialFaces,
      Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      simp [Tet.verts] at hv ⊢ <;> tauto

  have hx : x ∉ τ.verts.toFinset := by
    simp at hd
    simp [Tet.verts]
    aesop

  refine ⟨?_, ?_, ?_⟩

  · intro Q hQ hxQ
    change Q ∈ shellingSupports rest at hQ
    simp only [shellingSupports, Finset.mem_image,
      List.mem_toFinset] at hQ

    obtain ⟨ρ, hρ, heq⟩ := hQ

    apply hfresh ρ hρ
    apply List.mem_toFinset.mp
    rw [heq]
    exact hxQ

  · intro f hf hxf
    exact hx (hsub f hf hxf)

  · intro f hf
    exact ⟨τ.verts.toFinset, by simp [shellingInitialState],
      hsub f hf⟩

theorem shelling_initial_supports
    (τ : Tet) (x : Nat) (rest : List Tet)
    (hd : [τ.v0,τ.v1,τ.v2,τ.v3,x].Nodup) :
    (shellingInitialState τ rest).supports x =
      shellingSupports
        ((τ.freshStellarSite x hd).headStellar rest).tets := by

  let s := τ.freshStellarSite x hd

  have c0 :
      insert x ({τ.v0,τ.v1,τ.v2} : Finset Nat) =
        s.sourceTet₀.verts.toFinset := by
    ext v
    simp [s, Tet.freshStellarSite,
      Move41Site.sourceTet₀, Tet.verts] <;> tauto

  have c1 :
      insert x ({τ.v0,τ.v1,τ.v3} : Finset Nat) =
        s.sourceTet₁.verts.toFinset := by
    ext v
    simp [s, Tet.freshStellarSite,
      Move41Site.sourceTet₁, Tet.verts] <;> tauto

  have c2 :
      insert x ({τ.v0,τ.v2,τ.v3} : Finset Nat) =
        s.sourceTet₂.verts.toFinset := by
    ext v
    simp [s, Tet.freshStellarSite,
      Move41Site.sourceTet₂, Tet.verts] <;> tauto

  have c3 :
      insert x ({τ.v1,τ.v2,τ.v3} : Finset Nat) =
        s.sourceTet₃.verts.toFinset := by
    ext v
    simp [s, Tet.freshStellarSite,
      Move41Site.sourceTet₃, Tet.verts] <;> tauto

  change
    (shellingInitialState τ rest).supports x =
      shellingSupports (s.headStellar rest).tets

  simp only [Move41Site.headStellar, shellingSupports_cons]

  ext Q
  simp [ShellingBoundaryState.supports,
    shellingInitialState, shellingInitialFaces,
    Finset.image_insert, Finset.image_singleton,
    c0, c1, c2, c3] <;> tauto

/--
An explicit full-intersection boundary shelling
from a fresh stellar insertion yields an actual
finite topology-preserving Pachner path.

No supplied Pachner legality, cone provenance,
ambient saturation or endpoint homeomorphism
is required.
-/
theorem full_boundary_shelling_to_PachnerPath
    (τ : Tet) (x : Nat) (rest : List Tet)
    (hd : [τ.v0,τ.v1,τ.v2,τ.v3,x].Nodup)
    (hcore : ClosedTriangulationCore
      ({tets := τ :: rest} : Triangulation))
    (hfresh : ∀ ρ ∈ rest, x ∉ ρ.verts)
    (hM :
      TriangulationRealizationIsClosedConnectedTopologicalThreeManifold
        ({tets := τ :: rest} : Triangulation))
    (T : ShellingBoundaryState)
    (run : ShellingBoundaryRun x
      (shellingInitialState τ rest) T) :
    ∃ L : Triangulation,
      shellingSupports L.tets = T.supports x ∧
      ClosedTriangulationCore L ∧
      StabilizedSequence.LegalPath
        ({tets := τ :: rest} : Triangulation) L ∧
      Nonempty
        (triangulationTopologicalGeometricCarrier
          ({tets := τ :: rest} : Triangulation) ≃ₜ
          triangulationTopologicalGeometricCarrier L) := by

  have hinit :=
    shelling_initial_invariant τ x rest hd hfresh

  obtain ⟨_, hsweep⟩ :=
    shelling_boundary_run_realizes run hinit

  rw [shelling_initial_supports τ x rest hd] at hsweep

  exact fresh_head_shelling_sweep_realizes
    τ x hd rest hcore hfresh hM
    (T.supports x) hsweep

end Poincare

#print axioms Poincare.ShellingBoundaryStep.preserves_invariant
#print axioms Poincare.shelling_boundary_kind_attachment
#print axioms Poincare.shelling_boundary_run_realizes
#print axioms Poincare.full_boundary_shelling_to_PachnerPath
