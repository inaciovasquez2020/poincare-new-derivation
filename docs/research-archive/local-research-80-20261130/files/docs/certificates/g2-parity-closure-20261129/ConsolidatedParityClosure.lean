
import Poincare.CarrierPositiveCoordinateCover
import Poincare.VertexLinkMod2Chain
import Poincare.TriangulationTopologicalManifoldVertexLinkSimplyConnectedness
import Poincare.TriangulationTopologicalManifoldVertexLinkStarConnectedness
import Poincare.GlobalMove32WitnessedSourceFaceReentry
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Tactic.Abel


import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Algebra.CharP.Two
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
Adapted from frenzymath/PoincareConjecture
revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2
CoverSections.lean.

No Poincare theorem or sphere recognition imported.
-/

namespace Poincare.ExternalTransfer

theorem covering_section_of_simplyConnected
    {E X : Type*}
    [TopologicalSpace E]
    [TopologicalSpace X]
    [SimplyConnectedSpace X]
    [LocPathConnectedSpace X]
    {p : E → X}
    (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) :
    ∃ s : C(X, E), ∀ x, p (s x) = x := by
  classical
  let x₀ : X := Classical.arbitrary X
  obtain ⟨y₀, hy₀⟩ := hsurj x₀
  obtain ⟨s, ⟨_, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts
      (ContinuousMap.id X) x₀ y₀ hy₀
  exact ⟨s, fun x => congrFun hs x⟩

#print axioms covering_section_of_simplyConnected

end Poincare.ExternalTransfer

namespace Poincare.ExternalTransfer

theorem covering_injective_of_continuous_section
    {E X : Type*}
    [TopologicalSpace E]
    [TopologicalSpace X]
    [PreconnectedSpace E]
    {p : E → X}
    (hp : IsCoveringMap p)
    (s : C(X, E))
    (hs : ∀ x, p (s x) = x)
    (x₀ : X) :
    Function.Injective p := by
  have heq : (fun y => s (p y)) = id := by
    apply hp.eq_of_comp_eq
      (s.continuous.comp hp.continuous)
      continuous_id
      (a := s x₀)
    · exact funext fun y => hs (p y)
    · exact congrArg s (hs x₀)
  have hinverse : Function.LeftInverse s p :=
    fun y => congrFun heq y
  exact hinverse.injective

#print axioms covering_injective_of_continuous_section

end Poincare.ExternalTransfer

/-!
Adapted from frenzymath/PoincareConjecture
revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2
SimplicialCocycleCover.lean.

The construction is generalized to an actual open cover.
No sphere recognition or Poincare theorem is imported.
-/

namespace Poincare.ExternalTransfer

open Set Topology

structure OpenCoverModTwoCocycle
    (ι X : Type*) [TopologicalSpace X] where
  U : ι → Set X
  isOpen_U : ∀ i, IsOpen (U i)
  covers : ∀ x : X, ∃ i, x ∈ U i
  value : ι → ι → ZMod 2
  diagonal : ∀ i, value i i = 0
  compose :
    ∀ i j k x,
      x ∈ U i →
      x ∈ U j →
      x ∈ U k →
      value i j + value j k = value i k

namespace OpenCoverModTwoCocycle

variable {ι X : Type*} [TopologicalSpace X]

noncomputable def bundle
    (c : OpenCoverModTwoCocycle ι X) :
    FiberBundleCore ι X (ZMod 2) where
  baseSet := c.U
  isOpen_baseSet := c.isOpen_U
  indexAt x := Classical.choose (c.covers x)
  mem_baseSet_at x :=
    Classical.choose_spec (c.covers x)
  coordChange i j _ b := b + c.value i j
  coordChange_self i _ _ b := by
    rw [c.diagonal i, add_zero]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology :
      Continuous (fun b : ZMod 2 => b + c.value i j)).comp
      continuous_snd).continuousOn
  coordChange_comp i j k x hx b := by
    have hc :=
      c.compose i j k x hx.1.1 hx.1.2 hx.2
    exact (add_assoc b (c.value i j) (c.value j k)).trans
      (congrArg (b + ·) hc)

theorem bundle_isCoveringMap
    (c : OpenCoverModTwoCocycle ι X) :
    IsCoveringMap c.bundle.proj :=
  FiberBundle.isCoveringMap
    (F := ZMod 2) (E := c.bundle.Fiber)

#print axioms bundle
#print axioms bundle_isCoveringMap

end OpenCoverModTwoCocycle
end Poincare.ExternalTransfer

namespace Poincare.ExternalTransfer
namespace OpenCoverModTwoCocycle

open Set Topology

variable {ι X : Type*} [TopologicalSpace X]

/--
A continuous section of the actual cocycle cover
induces a vertex potential on every connected
nonempty member of the open cover.
-/
theorem exact_of_simplyConnected
    [SimplyConnectedSpace X]
    [LocPathConnectedSpace X]
    (c : OpenCoverModTwoCocycle ι X)
    (hne : ∀ i, (c.U i).Nonempty)
    (hconn : ∀ i, IsPreconnected (c.U i)) :
    ∃ a : ι → ZMod 2,
      ∀ i j q, q ∈ c.U i → q ∈ c.U j →
        c.value i j = a i + a j := by
  classical

  obtain ⟨s, hs⟩ :=
    covering_section_of_simplyConnected
      c.bundle_isCoveringMap
      (fun q => ⟨⟨q, (0 : ZMod 2)⟩, rfl⟩)

  let label : ι → X → ZMod 2 :=
    fun i q => (c.bundle.localTriv i (s q)).2

  have hmaps (i : ι) :
      MapsTo s (c.U i)
        (c.bundle.localTriv i).source := by
    intro q hq
    change c.bundle.proj (s q) ∈ c.U i
    rw [hs q]
    exact hq

  have hcont (i : ι) :
      ContinuousOn (label i) (c.U i) := by
    exact ((c.bundle.localTriv i).continuousOn.comp
      s.continuous.continuousOn (hmaps i)).snd

  let a : ι → ZMod 2 :=
    fun i => label i (Classical.choose (hne i))

  have ha (i : ι) (q : X) (hq : q ∈ c.U i) :
      label i q = a i :=
    (hconn i).constant (hcont i) hq
      (Classical.choose_spec (hne i))

  refine ⟨a, ?_⟩
  intro i j q hi hj

  have hp : (s q).1 = q := hs q

  have hi' : (s q).1 ∈ c.U i := by
    rw [hp]
    exact hi

  have hj' : (s q).1 ∈ c.U j := by
    rw [hp]
    exact hj

  have hk :
      (s q).1 ∈ c.U (c.bundle.indexAt (s q).1) :=
    c.bundle.mem_baseSet_at _

  let b : ZMod 2 := (s q).2

  have hlabel (k : ι) :
      label k q =
        b + c.value (c.bundle.indexAt (s q).1) k := by
    rfl

  have htransition :
      label i q + c.value i j = label j q := by
    rw [hlabel i, hlabel j, add_assoc,
      c.compose (c.bundle.indexAt (s q).1)
        i j (s q).1 hk hi' hj']


  have heq : a i + c.value i j = a j := by
    rw [← ha i q hi, ← ha j q hj]
    exact htransition

  calc
    c.value i j = a i + (a i + c.value i j) := by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    _ = a i + a j := by rw [heq]

#print axioms exact_of_simplyConnected

end OpenCoverModTwoCocycle
end Poincare.ExternalTransfer



namespace Poincare

open Set Topology

private theorem consolidated_tetBody_subset_carrier
    (K : Triangulation) {t : Tet} (ht : t ∈ K.tets) :
    triangulationTopologicalTetBody t ⊆
      (triangulationTopologicalGeometricComplex K).space := by
  intro p hp
  rw [triangulationTopologicalGeometricComplex_space_eq_tetrahedronUnion]
  simp only [Set.mem_iUnion]
  exact ⟨t, ht, hp⟩

private theorem consolidated_vertex_mem_tetBody
    (t : Tet) {v : Nat} (hv : v ∈ t.verts) :
    triangulationTopologicalGeometricVertex v ∈
      triangulationTopologicalTetBody t := by
  apply subset_convexHull ℝ _
  exact ⟨v, List.mem_toFinset.mpr hv, rfl⟩

/-- The actual finite carrier is locally path connected:
it is a quotient of a finite disjoint union of compact
convex tetrahedral bodies. -/
theorem consolidated_carrier_locPathConnected
    (K : Triangulation) :
    LocPathConnectedSpace
      (triangulationTopologicalGeometricCarrier K) := by
  classical

  let T := ↥K.tets.toFinset
  let D (t : T) := ↥(triangulationTopologicalTetBody t.1)

  letI : ∀ t : T, CompactSpace (D t) := fun t => by
    apply isCompact_iff_compactSpace.mp
    change IsCompact (convexHull ℝ
      (triangulationTopologicalGeometricVertex ''
        (↑t.1.verts.toFinset : Set Nat)))
    exact (t.1.verts.toFinset.finite_toSet.image _).isCompact_convexHull ℝ

  letI : ∀ t : T, LocPathConnectedSpace (D t) := fun t => by
    apply Convex.locPathConnectedSpace
    exact convex_convexHull ℝ _

  let f : (Σ t : T, D t) →
      triangulationTopologicalGeometricCarrier K :=
    fun p => ⟨p.2.1,
      consolidated_tetBody_subset_carrier K
        (List.mem_toFinset.mp p.1.2) p.2.2⟩

  have hf : Continuous f := by
    apply continuous_sigma
    intro t
    exact continuous_subtype_val.subtype_mk _

  have hsurj : Function.Surjective f := by
    intro p
    let x : Nat → ℝ := p.1
    have hp : x ∈ (triangulationTopologicalGeometricComplex K).space := p.2
    rw [triangulationTopologicalGeometricComplex_space_eq_tetrahedronUnion] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨t, ht, hpt⟩ := hp
    refine ⟨⟨⟨t, List.mem_toFinset.mpr ht⟩,
      ⟨p.1, hpt⟩⟩, ?_⟩
    apply Subtype.ext
    rfl

  letI : T2Space (Nat → ℝ) := Pi.t2Space

  letI : T2Space
      (triangulationTopologicalGeometricCarrier K) :=
    T2Space.of_injective_continuous
      (f := fun p : triangulationTopologicalGeometricCarrier K =>
        (p.1 : Nat → ℝ))
      (fun _ _ h => Subtype.ext h)
      continuous_subtype_val

  exact
    (hf.isClosedMap.isQuotientMap hf hsurj).locPathConnectedSpace

/-- The actual positive-coordinate star is preconnected. -/
theorem consolidated_positive_star_preconnected
    (K : Triangulation) {v : Nat}
    (hv : v ∈ vertexSupport K) :
    IsPreconnected
      (triangulationTopologicalPositiveCoordinate K v) := by
  let S : Set (Nat → ℝ) :=
    {p | p ∈ (triangulationTopologicalGeometricComplex K).space ∧
      0 < p v}

  have hvone :
      triangulationTopologicalGeometricVertex v v = 1 := by
    simp [triangulationTopologicalGeometricVertex]

  have hbase :
      triangulationTopologicalGeometricVertex v ∈ S := by
    refine ⟨
      triangulationTopologicalGeometricVertex_mem_space_of_mem_vertexSupport
        K hv, ?_⟩
    rw [hvone]
    norm_num

  have hstar :
      StarConvex ℝ (triangulationTopologicalGeometricVertex v) S := by
    intro y hy a b ha hb hab

    have hyspace := hy.1
    rw [triangulationTopologicalGeometricComplex_space_eq_tetrahedronUnion]
      at hyspace
    simp only [Set.mem_iUnion] at hyspace

    obtain ⟨t, ht, hyt⟩ := hyspace

    have hvt : v ∈ t.verts := by
      by_contra hn
      have hz :=
        triangulationTopologicalTetBody_coordinate_eq_zero_of_not_mem
          t v hn hyt
      have hp := hy.2
      linarith

    have hbody :
        a • triangulationTopologicalGeometricVertex v +
          b • y ∈ triangulationTopologicalTetBody t :=
      (convex_convexHull ℝ _)
        (consolidated_vertex_mem_tetBody t hvt)
        hyt ha hb hab

    refine ⟨consolidated_tetBody_subset_carrier K ht hbody, ?_⟩
    change 0 < (a • triangulationTopologicalGeometricVertex v + b • y) v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvone, mul_one]

    have hypos : 0 < y v := hy.2
    by_cases haz : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [haz, hb1] using hypos
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
      exact add_pos_of_pos_of_nonneg hap (mul_nonneg hb hypos.le)

  have hpath := hstar.isPathConnected hbase

  have hsub :
      S ⊆ (triangulationTopologicalGeometricComplex K).space :=
    fun _ h => h.1

  have hpre :
      IsPathConnected
        ((fun p : triangulationTopologicalGeometricCarrier K =>
          p.1) ⁻¹' S) :=
    IsPathConnected.preimage_coe hpath hsub

  have heq :
      ((fun p : triangulationTopologicalGeometricCarrier K =>
        p.1) ⁻¹' S) =
        triangulationTopologicalPositiveCoordinate K v := by
    ext p
    change
      (p.1 ∈ (triangulationTopologicalGeometricComplex K).space ∧
        0 < p.1 v) ↔ 0 < p.1 v
    exact ⟨fun h => h.2, fun h => ⟨p.2, h⟩⟩

  rw [← heq]
  exact IsConnected.isPreconnected
    (IsPathConnected.isConnected hpre)

/-- Actual represented pairs have a common positive-coordinate point. -/
private theorem consolidated_pair_overlap
    (K : Triangulation) {t : Tet} (ht : t ∈ K.tets)
    {a b : Nat} (ha : a ∈ t.verts) (hb : b ∈ t.verts) :
    ∃ p : triangulationTopologicalGeometricCarrier K,
      0 < p.1 a ∧ 0 < p.1 b := by

  let p :=
    (1 / 2 : ℝ) • triangulationTopologicalGeometricVertex a +
    (1 / 2 : ℝ) • triangulationTopologicalGeometricVertex b

  have hp : p ∈ triangulationTopologicalTetBody t :=
    (convex_convexHull ℝ _)
      (consolidated_vertex_mem_tetBody t ha)
      (consolidated_vertex_mem_tetBody t hb)
      (by norm_num) (by norm_num) (by norm_num)

  refine ⟨⟨p, consolidated_tetBody_subset_carrier K ht hp⟩, ?_, ?_⟩
  · by_cases h : a = b
    · subst b
      simp [p, triangulationTopologicalGeometricVertex] <;> norm_num
    · simp [p, triangulationTopologicalGeometricVertex, h, Ne.symm h] <;>
        norm_num
  · by_cases h : a = b
    · subst b
      simp [p, triangulationTopologicalGeometricVertex] <;> norm_num
    · simp [p, triangulationTopologicalGeometricVertex, h, Ne.symm h] <;>
        norm_num

/-- Instantiate the verified external cocycle theorem on the
actual represented carrier, without grid subdivision. -/
theorem g2_ambient_cocycle_exact_candidate
    {K : Triangulation} (hSC : TriangulationRealizationSimplyConnected K)
    (w : Nat → Nat → ZMod 2)
    (hzero : ∀ a, w a a = 0)
    (hsym : ∀ a b, w a b = w b a)
    (htri : ∀ t ∈ K.tets, ∀ a b c : Nat,
      a ∈ t.verts → b ∈ t.verts → c ∈ t.verts →
      w a b + w b c + w c a = 0) :
    ∃ A : Nat → ZMod 2, ∀ t ∈ K.tets, ∀ a b,
      a ∈ t.verts → b ∈ t.verts → w a b = A a + A b := by

  classical
  let X := triangulationTopologicalGeometricCarrier K
  let V := {v : Nat // v ∈ vertexSupport K}

  letI : SimplyConnectedSpace X := hSC
  letI : LocPathConnectedSpace X :=
    consolidated_carrier_locPathConnected K

  let c : ExternalTransfer.OpenCoverModTwoCocycle V X :=
    {
      U := fun i => triangulationTopologicalPositiveCoordinate K i.1
      isOpen_U := fun i =>
        triangulationTopologicalPositiveCoordinate_isOpen K i.1
      covers := by
        intro p
        obtain ⟨v, hv, hp⟩ :=
          carrier_exists_vertexSupport_coordinate_pos p
        exact ⟨⟨v, hv⟩, hp⟩
      value := fun i j => w i.1 j.1
      diagonal := fun i => hzero i.1
      compose := by
        intro i j k p hi hj hk

        let x : Nat → ℝ := p.1
        have hp : x ∈ (triangulationTopologicalGeometricComplex K).space := p.2
        rw [triangulationTopologicalGeometricComplex_space_eq_tetrahedronUnion]
          at hp
        simp only [Set.mem_iUnion] at hp
        obtain ⟨t, ht, hpt⟩ := hp

        have hm (v : Nat) (hv : 0 < p.1 v) : v ∈ t.verts := by
          by_contra hn
          have hz :=
            triangulationTopologicalTetBody_coordinate_eq_zero_of_not_mem
              t v hn hpt
          linarith

        have hz := htri t ht i.1 j.1 k.1
          (hm i.1 hi) (hm j.1 hj) (hm k.1 hk)

        rw [hsym k.1 i.1] at hz

        calc
          w i.1 j.1 + w j.1 k.1 =
              (w i.1 j.1 + w j.1 k.1 + w i.1 k.1) +
                w i.1 k.1 := by
                  rw [add_assoc (w i.1 j.1 + w j.1 k.1),
                    CharTwo.add_self_eq_zero, add_zero]
          _ = w i.1 k.1 := by rw [hz, zero_add]
    }

  have hne (i : V) : (c.U i).Nonempty := by
    refine ⟨triangulationTopologicalCarrierVertex K i.1 i.2, ?_⟩
    change 0 < (triangulationTopologicalCarrierVertex K i.1 i.2).1 i.1
    rw [triangulationTopologicalCarrierVertex_coordinate]
    norm_num

  have hc (i : V) : IsPreconnected (c.U i) :=
    consolidated_positive_star_preconnected K i.2

  obtain ⟨A, hA⟩ := c.exact_of_simplyConnected hne hc

  let B (v : Nat) : ZMod 2 :=
    if hv : v ∈ vertexSupport K then A ⟨v, hv⟩ else 0

  refine ⟨B, ?_⟩
  intro t ht a b ha hb

  have hs (v : Nat) (hv : v ∈ t.verts) :
      v ∈ vertexSupport K := by
    rw [mem_vertexSupport_iff]
    simp only [allVerts, List.mem_flatMap]
    exact ⟨t, ht, hv⟩

  obtain ⟨p, hpa, hpb⟩ :=
    consolidated_pair_overlap K ht ha hb

  have he :=
    hA ⟨a, hs a ha⟩ ⟨b, hs b hb⟩ p hpa hpb

  simpa only [c, B, dif_pos (hs a ha), dif_pos (hs b hb)] using he

#print axioms consolidated_carrier_locPathConnected
#print axioms consolidated_positive_star_preconnected
#print axioms g2_ambient_cocycle_exact_candidate

end Poincare


/-!
Append after G2ClosedPrimalWalkCandidate.lean in the existing temporary
G2 piecewise-loop compilation, with the extra import
  import Poincare.TriangulationTopologicalManifoldVertexLinkSimplyConnectedness
in the initial import block.
Pinned PR #200 head: 0abea229aac60357bf49520b98ba8f244bd78fc4.
NOT_RUN. This is a candidate, not a kernel certificate.
The padded records encode triangle supports only. No closed-core,
nondegeneracy, manifold or Pachner claim is made for the auxiliary record list.
-/

namespace Poincare

private def g2LinkPaddedTet (s : LinkTriangle) : Tet :=
  ⟨s.v0, s.v1, s.v2, s.v2⟩

private def g2LinkSupportCarrier (K : Triangulation) (v : Nat) : Triangulation :=
  ⟨(vertexLinkTriangles K v).map g2LinkPaddedTet⟩

private theorem g2LinkPaddedTet_mem (s : LinkTriangle) (x : Nat) :
    x ∈ (g2LinkPaddedTet s).verts ↔ x ∈ s.verts := by
  simp [g2LinkPaddedTet, Tet.verts, LinkTriangle.verts]

private theorem g2LinkPaddedTet_support (s : LinkTriangle) :
    (g2LinkPaddedTet s).verts.toFinset = s.verts.toFinset := by
  ext x
  simpa only [List.mem_toFinset] using g2LinkPaddedTet_mem s x

/-- The auxiliary carrier is literally the original vertex-link subset of
Pi-space, not a thickening or a new geometric construction. -/
private theorem g2LinkSupportCarrier_space (K : Triangulation) (v : Nat) :
    (triangulationTopologicalGeometricComplex (g2LinkSupportCarrier K v)).space =
      triangulationTopologicalVertexLink K v := by
  classical
  rw [triangulationTopologicalGeometricComplex_space_eq_tetrahedronUnion]
  ext p
  simp only [Set.mem_iUnion]
  rw [mem_triangulationTopologicalVertexLink_iff]
  constructor
  · rintro ⟨tau, htau, hp⟩
    change tau ∈ (vertexLinkTriangles K v).map g2LinkPaddedTet at htau
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp htau
    refine ⟨s, hs, ?_⟩
    simpa only [triangulationTopologicalTetBody, g2LinkPaddedTet_support] using hp
  · rintro ⟨s, hs, hp⟩
    refine ⟨g2LinkPaddedTet s, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨s, hs, rfl⟩
    · simpa only [triangulationTopologicalTetBody, g2LinkPaddedTet_support] using hp


end Poincare



namespace Poincare

theorem g2_vertex_link_cocycle_exact_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    {v : Nat} (hv : v ∈ vertexSupport K)
    (w : Nat → Nat → ZMod 2)
    (hzero : ∀ a, w a a = 0)
    (hsym : ∀ a b, w a b = w b a)
    (htri : ∀ s : LinkTriangle, s ∈ vertexLinkTriangles K v →
      ∀ a b c : Nat, a ∈ s.verts → b ∈ s.verts → c ∈ s.verts →
      w a b + w b c + w c a = 0) :
    ∃ A : Nat → ZMod 2, ∀ s ∈ vertexLinkTriangles K v,
      ∀ a b, a ∈ s.verts → b ∈ s.verts → w a b = A a + A b := by

  have hSC :
      TriangulationRealizationSimplyConnected (g2LinkSupportCarrier K v) := by
    rw [triangulationRealizationSimplyConnected_iff_isSimplyConnected_space,
      g2LinkSupportCarrier_space]
    exact triangulationTopologicalVertexLink_simplyConnected_of_topologicalThreeManifold
      K hcore hM hv

  have ht : ∀ t ∈ (g2LinkSupportCarrier K v).tets,
      ∀ a b c : Nat, a ∈ t.verts → b ∈ t.verts → c ∈ t.verts →
        w a b + w b c + w c a = 0 := by
    intro t ht a b c ha hb hc
    change t ∈ (vertexLinkTriangles K v).map g2LinkPaddedTet at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact htri s hs a b c
      ((g2LinkPaddedTet_mem s a).1 ha)
      ((g2LinkPaddedTet_mem s b).1 hb)
      ((g2LinkPaddedTet_mem s c).1 hc)

  obtain ⟨A, hA⟩ :=
    g2_ambient_cocycle_exact_candidate hSC w hzero hsym ht

  refine ⟨A, ?_⟩
  intro s hs a b ha hb

  exact hA (g2LinkPaddedTet s)
    (List.mem_map.mpr ⟨s, hs, rfl⟩) a b
    ((g2LinkPaddedTet_mem s a).2 ha)
    ((g2LinkPaddedTet_mem s b).2 hb)

#print axioms g2_vertex_link_cocycle_exact_candidate

end Poincare


/-!
Append after G2CocyclePotentialCandidate.lean, with imports
  Poincare.VertexLinkMod2Chain
  Mathlib.LinearAlgebra.Dual.Lemmas
in the initial import block. Pinned parent fa2acb2cd3c1db7a7c0a6fa777485217b5a28edf.
NOT_RUN. The conclusion uses the actual represented boundary maps.
-/
namespace Poincare
open scoped BigOperators

private theorem g2Functional_coordinate_sum {E : Type*} [Fintype E] [DecidableEq E]
    (f : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2) (z : E → ZMod 2) :
    f z = ∑ e : E, z e * f (Pi.single e 1) := by
  have hz : (∑ e : E, z e • (Pi.single e 1 : E → ZMod 2)) = z := by
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single e]
    · simp
    · intro j _ hj
      simp [hj, Ne.symm hj]
    · simp
  calc
    f z = f (∑ e : E, z e • (Pi.single e 1 : E → ZMod 2)) := congrArg f hz.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

private theorem g2Nodup_list_sum {E : Type*} [DecidableEq E]
    (l : List E) (h : l.Nodup) (f : E → ZMod 2) :
    (∑ e ∈ l.toFinset, f e) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hn := List.nodup_cons.mp h
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hn.1), ih hn.2] <;> rfl

/-- The actual mod-two link chain complex is exact in degree one. -/
theorem g2_vertex_link_mod2_h1_zero_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    {v : Nat} (hv : v ∈ vertexSupport K) : VertexLinkMod2H1Zero K hcore v := by
  classical
  let E := VertexLinkMod2Edge K hcore v
  let V := VertexLinkMod2Vertex K v
  let T := VertexLinkMod2Triangle K v
  let D1 := vertexLinkMod2BoundaryOne K hcore v
  let D2 := vertexLinkMod2BoundaryTwo K hcore v
  change LinearMap.ker D1 = LinearMap.range D2
  apply le_antisymm
  · intro z hz
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range D2) z).mp
    intro φ hφ
    let coeff (e : LinkEdge) : ZMod 2 :=
      if he : e ∈ vertexLinkEdges K hcore v then
        φ (Pi.single (⟨e, List.mem_toFinset.mpr he⟩ : E) 1) else 0
    have hcoeff (e : E) : coeff e.1 = φ (Pi.single e 1) := by
      simp only [coeff, dif_pos (List.mem_toFinset.mp e.2)]
      have heq : (⟨e.1, List.mem_toFinset.mpr (List.mem_toFinset.mp e.2)⟩ : E) = e := by
        apply Subtype.ext
        rfl
      rw [heq]
    let w (a b : Nat) : ZMod 2 :=
      if hab : a ≠ b then coeff (LinkEdge.ofDistinct a b hab) else 0
    have hzero (a : Nat) : w a a = 0 := by simp [w]
    have hsym (a b : Nat) : w a b = w b a := by
      by_cases hab : a = b
      · subst b; rfl
      · simp only [w, dif_pos hab, dif_pos (Ne.symm hab)]
        rw [LinkEdge.ofDistinct_symm a b hab]
    have htriangle (s : LinkTriangle) (hs : s ∈ vertexLinkTriangles K v) :
        ∀ a b c : Nat, a ∈ s.verts → b ∈ s.verts → c ∈ s.verts →
          w a b + w b c + w c a = 0 := by
      let t : T := ⟨s, List.mem_toFinset.mpr hs⟩
      have hφzero : φ (D2 (Pi.single t 1)) = 0 :=
        (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨_, rfl⟩
      rw [g2Functional_coordinate_sum] at hφzero
      simp only [D2, vertexLinkMod2BoundaryTwo, Matrix.mulVecLin_apply,
        Matrix.mulVec_single_one, Matrix.col_apply, vertexLinkMod2BoundaryTwoMatrix] at hφzero
      simp_rw [← hcoeff, ite_mul, one_mul, zero_mul] at hφzero
      let S := (vertexLinkEdges K hcore v).toFinset
      change (∑ e : ↥S, if e.1.InTriangle s then coeff e.1 else 0) = 0 at hφzero
      rw [Finset.univ_eq_attach S, Finset.sum_attach S (fun e : LinkEdge =>
        if e.InTriangle s then coeff e else 0), ← Finset.sum_filter,
        vertexLinkEdges_filter_inTriangle K hcore v s hs] at hφzero
      rw [g2Nodup_list_sum _ (LinkTriangle.edges_nodup s
        (vertexLinkTriangles_triangle_nodup K hcore v s hs))] at hφzero
      have hn := vertexLinkTriangles_triangle_nodup K hcore v s hs
      rcases s with ⟨x, y, z'⟩
      have hnd : (x ≠ y ∧ x ≠ z') ∧ y ≠ z' := by
        simpa [LinkTriangle.verts] using hn
      have hcanon : w x y + w x z' + w y z' = 0 := by
        simpa [LinkTriangle.edges, w, hnd.1.1, hnd.1.2, hnd.2, add_assoc] using hφzero
      have hyx := hsym y x
      have hzx := hsym z' x
      have hzy := hsym z' y
      intro a b c ha hb hc
      simp only [LinkTriangle.verts, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;>
        simp only [hzero, hyx, hzx, hzy, add_zero, zero_add, CharTwo.add_self_eq_zero]
      all_goals simpa only [add_comm, add_left_comm, add_assoc] using hcanon
    obtain ⟨A, hA⟩ := g2_vertex_link_cocycle_exact_candidate hcore hM hv w hzero hsym htriangle
    have hweights (e : E) : φ (Pi.single e 1) = A e.1.lo + A e.1.hi := by
      have he := List.mem_toFinset.mp e.2
      obtain ⟨s, hs, hlo, hhi⟩ := (mem_vertexLinkEdges_iff K hcore v e.1).mp he
      have hcanonical := (vertexLinkRepresentedEdge_has_canonical_endpoints K hcore v e.1 he).2.2
      have h := hA s hs e.1.lo e.1.hi hlo hhi
      simp only [w, dif_pos e.1.sorted.ne, ← hcanonical, hcoeff] at h
      exact h
    let ψ : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      ∑ x : V, A x.1 • (LinearMap.proj x : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    have hψ (x : V) : ψ (Pi.single x 1) = A x.1 := by
      simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hj
        simp [Pi.single_apply, hj, Ne.symm hj]
      · simp
    have hfactor : φ = ψ.comp D1 := by
      apply (Pi.basisFun (ZMod 2) E).ext
      intro e
      simp only [Pi.basisFun_apply, LinearMap.comp_apply]
      have he := List.mem_toFinset.mp e.2
      have hend := vertexLinkRepresentedEdge_has_canonical_endpoints K hcore v e.1 he
      let lo : V := ⟨e.1.lo, List.mem_toFinset.mpr hend.1⟩
      let hi : V := ⟨e.1.hi, List.mem_toFinset.mpr hend.2.1⟩
      have hne : lo ≠ hi := fun h => e.1.sorted.ne (congrArg Subtype.val h)
      have hcol : D1 (Pi.single e 1) = Pi.single lo 1 + Pi.single hi 1 := by
        funext x
        simp only [D1, vertexLinkMod2BoundaryOne, Matrix.mulVecLin_apply,
          Matrix.mulVec_single_one, Matrix.col_apply, vertexLinkMod2BoundaryOneMatrix,
          Pi.add_apply, Pi.single_apply]
        have hlo : x.1 = e.1.lo ↔ x = lo := by
          constructor
          · intro h
            apply Subtype.ext
            change x.1 = e.1.lo
            exact h
          · intro h
            change x.1 = lo.1
            exact congrArg (fun t : V => t.1) h
        have hhi : x.1 = e.1.hi ↔ x = hi := by
          constructor
          · intro h
            apply Subtype.ext
            change x.1 = e.1.hi
            exact h
          · intro h
            change x.1 = hi.1
            exact congrArg (fun t : V => t.1) h
        simp only [hlo, hhi]
        by_cases hl : x = lo
        · subst x; simp [hne, Ne.symm hne]
        · by_cases hh : x = hi
          · subst x; simp [hne, Ne.symm hne]
          · simp [hl, hh, Ne.symm hl, Ne.symm hh]
      rw [hcol, map_add, hψ, hψ, hweights]
    rw [hfactor, LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero]
  · rintro z ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    have hcomp : D1.comp D2 = 0 := vertexLinkMod2_boundary_one_comp_boundary_two K hcore v
    exact LinearMap.congr_fun hcomp y

#print axioms g2_vertex_link_mod2_h1_zero_candidate
end Poincare


/-!
Append after the verified G2VertexLinkH1Candidate.lean in the same temporary
compilation. Parent: 83377d38bea2ce14a29a0c0f2f563860c8a190ab.
NOT_RUN. This proves local potential transport from actual link cycles;
the global face-cycle restriction and edge-star gluing remain separate.
-/
namespace Poincare
open scoped BigOperators

private theorem g2Pairwise_mem_of_symmetric {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ {a b}, r a b → r b a) {l : List α} (hp : l.Pairwise r)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : r a b := by
  induction hp with
  | nil => simp at ha
  | @cons c l hhead htail ih =>
      rcases List.mem_cons.mp ha with rfl | haTail
      · have hbTail : b ∈ l := by
          rcases List.mem_cons.mp hb with h | h
          · exact (hne h.symm).elim
          · exact h
        exact hhead b hbTail
      · rcases List.mem_cons.mp hb with rfl | hbTail
        · exact hsymm (hhead a haTail)
        · exact ih haTail hbTail

/-- The represented tetrahedra containing v inject into actual link triangles. -/
theorem g2_link_extraction_injective_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    {v : Nat} {τ ρ : Tet} (hτ : τ ∈ K.tets) (hρ : ρ ∈ K.tets)
    {σ : LinkTriangle} (hσ : τ.linkTriangleAt? v = some σ)
    (hρσ : ρ.linkTriangleAt? v = some σ) : τ = ρ := by
  by_contra hne
  have hn : ¬ SameTetVertices τ ρ :=
    g2Pairwise_mem_of_symmetric
      (r := fun a b : Tet => ¬ SameTetVertices a b)
      (fun h h' => h (fun y => (h' y).symm)) hcore.2.1 hτ hρ hne
  apply hn
  intro y
  by_cases hyv : y = v
  · subst y
    have hvτ : v ∈ τ.verts := by
      rw [← τ.linkTriangleAt?_isSome_iff v]
      simp [hσ]
    have hvρ : v ∈ ρ.verts := by
      rw [← ρ.linkTriangleAt?_isSome_iff v]
      simp [hρσ]
    exact ⟨fun _ => hvρ, fun _ => hvτ⟩
  · exact (τ.mem_linkTriangleAt?_iff v y σ hσ hyv).symm.trans
      (ρ.mem_linkTriangleAt?_iff v y σ hρσ hyv)

/-- For a genuine link 1-cycle, a potential on ambient tetrahedra realizes
its coefficient on every represented link edge at the two actual cofaces. -/
theorem g2_local_tet_potential_of_link_cycle_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    {v : Nat} (hv : v ∈ vertexSupport K)
    (s : VertexLinkMod2Edge K hcore v → ZMod 2)
    (hs : s ∈ LinearMap.ker (vertexLinkMod2BoundaryOne K hcore v)) :
    ∃ B : Tet → ZMod 2, ∀ (e : VertexLinkMod2Edge K hcore v) (τ ρ : Tet),
      τ ∈ K.tets → ρ ∈ K.tets → τ ≠ ρ →
      v ∈ τ.verts → e.1.lo ∈ τ.verts → e.1.hi ∈ τ.verts →
      v ∈ ρ.verts → e.1.lo ∈ ρ.verts → e.1.hi ∈ ρ.verts →
      B τ + B ρ = s e := by
  classical
  have hH1 := g2_vertex_link_mod2_h1_zero_candidate hcore hM hv
  have hs' : s ∈ LinearMap.range (vertexLinkMod2BoundaryTwo K hcore v) := by
    rw [← (vertexLinkMod2H1Zero_iff K hcore v).1 hH1]
    exact hs
  obtain ⟨b, hb⟩ := hs'
  let T := VertexLinkMod2Triangle K v
  let B (τ : Tet) : ZMod 2 :=
    match τ.linkTriangleAt? v with
    | none => 0
    | some σ => if hm : σ ∈ vertexLinkTriangles K v then
        b (⟨σ, List.mem_toFinset.mpr hm⟩ : T) else 0
  refine ⟨B, ?_⟩
  intro e τ ρ hτ hρ hne hvτ hloτ hhiτ hvρ hloρ hhiρ
  obtain ⟨σ, hσ, hτσ⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
  obtain ⟨η, hη, hρη⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v ρ hρ hvρ
  have hση : σ ≠ η := by
    intro heq
    subst η
    exact hne (g2_link_extraction_injective_candidate hcore hτ hρ hτσ hρη)
  have he : e.1 ∈ vertexLinkEdges K hcore v := List.mem_toFinset.mp e.2
  have hrep := (mem_vertexLinkEdges_iff K hcore v e.1).1 he
  have hcenter := e.1.RepresentedAt_center_ne K hcore v hrep
  have heσ : e.1.InTriangle σ :=
    (τ.linkTriangleAt?_edge_iff v σ e.1 hτσ hcenter.1.symm hcenter.2.symm).2
      ⟨hvτ, hloτ, hhiτ⟩
  have heη : e.1.InTriangle η :=
    (ρ.linkTriangleAt?_edge_iff v η e.1 hρη hcenter.1.symm hcenter.2.symm).2
      ⟨hvρ, hloρ, hhiρ⟩
  let se : T := ⟨σ, List.mem_toFinset.mpr hσ⟩
  let re : T := ⟨η, List.mem_toFinset.mpr hη⟩
  have hcard : (Finset.univ.filter (fun t : T => e.1.InTriangle t.1)).card = 2 := by
    let S := (vertexLinkTriangles K v).toFinset
    rw [Finset.card_filter, Finset.univ_eq_attach S]
    rw [Finset.sum_attach S (fun t => if e.1.InTriangle t then 1 else 0)]
    rw [← Finset.card_filter]
    change ((vertexLinkTriangles K v).toFinset.filter (fun t => e.1.InTriangle t)).card = 2
    have heq : (vertexLinkTriangles K v).toFinset.filter (fun t => e.1.InTriangle t) =
        ((vertexLinkTriangles K v).filter (fun t => decide (e.1.InTriangle t))).toFinset := by
      ext; simp
    rw [heq, List.toFinset_card_of_nodup]
    · exact represented_linkEdge_link_incidence_two K hcore v e.1 hrep
    · exact (vertexLinkTriangles_nodup K hcore v).filter _
  have hsr : se ≠ re := fun h => hση (congrArg (fun t : T => t.1) h)
  have hfilter : Finset.univ.filter (fun t : T => e.1.InTriangle t.1) = {se, re} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [se, re, heσ, heη]
    · rw [hcard]
      simp [hsr]
  have hval := congrFun hb e
  simp only [vertexLinkMod2BoundaryTwo, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, vertexLinkMod2BoundaryTwoMatrix] at hval
  change (∑ t : T, (if e.1.InTriangle t.1 then 1 else 0) * b t) = s e at hval
  simp_rw [ite_mul, one_mul, zero_mul] at hval
  rw [← Finset.sum_filter, hfilter] at hval
  have hsum : b se + b re = s e := by
    have hnot : se ∉ ({re} : Finset T) := by
      simpa only [Finset.mem_singleton] using hsr
    rw [Finset.sum_insert hnot, Finset.sum_singleton] at hval
    exact hval
  have hBτ : B τ = b se := by simp only [B, hτσ, dif_pos hσ, se]
  have hBρ : B ρ = b re := by simp only [B, hρη, dif_pos hη, re]
  rw [hBτ, hBρ, hsum]

#print axioms g2_link_extraction_injective_candidate
#print axioms g2_local_tet_potential_of_link_cycle_candidate
end Poincare


/-!
Actual ambient face 2-chains and restriction to a represented vertex link.
Append after G2LocalTetPotentialCandidate.lean in the existing CI compilation.
Parent: 76f55cf1878d0286efd2968d99f81c87a847dac7. Lean NOT_RUN.
The face supports are unordered, deduplicated three-element subsets of actual
 tetrahedra. The cycle condition is the usual mod-two edge incidence equation.
-/
namespace Poincare
open scoped BigOperators

/-- Exactly the represented three-vertex supports, each counted once. -/
noncomputable def g2ActualFaces (K : Triangulation) : Finset (Finset Nat) := by
  letI : DecidableEq Tet := Classical.decEq Tet
  exact K.tets.toFinset.biUnion (fun t => t.verts.toFinset.powersetCard 3)

theorem g2_mem_actualFaces_iff (K : Triangulation) (f : Finset Nat) :
    f ∈ g2ActualFaces K ↔ f.card = 3 ∧
      ∃ t ∈ K.tets, f ⊆ t.verts.toFinset := by
  simp only [g2ActualFaces, Finset.mem_biUnion, List.mem_toFinset,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨t, ht, hsub, hc⟩
    exact ⟨hc, t, ht, hsub⟩
  · rintro ⟨hc, t, ht, hsub⟩
    exact ⟨t, ht, hsub, hc⟩

/-- The ambient boundary vanishes on each distinct pair of vertices.
Nonrepresented pairs have an empty incidence sum. -/
def g2ActualFaceCycle (K : Triangulation) (S : Finset Nat → ZMod 2) : Prop :=
  ∀ v x : Nat, v ≠ x →
    (∑ f ∈ (g2ActualFaces K).filter (fun f => v ∈ f ∧ x ∈ f), S f) = 0

private theorem g2_pair_ofDistinct (a b : Nat) (h : a ≠ b) :
    ({(LinkEdge.ofDistinct a b h).lo, (LinkEdge.ofDistinct a b h).hi} : Finset Nat) = {a,b} := by
  by_cases hab : a < b
  · simp [LinkEdge.ofDistinct, hab]
  · ext y
    simp [LinkEdge.ofDistinct, hab, or_comm]

private theorem g2_link_vertex_ne_center {K : Triangulation}
    (hcore : ClosedTriangulationCore K) {v x : Nat}
    (hx : x ∈ vertexLinkVertices K v) : v ≠ x := by
  obtain ⟨σ, hσ, hxσ⟩ := (mem_vertexLinkVertices_iff K v x).1 hx
  obtain ⟨τ, hτ, hExtract⟩ := (mem_vertexLinkTriangles_iff K v σ).1 hσ
  intro h
  exact (τ.linkTriangleAt?_vertex_not_mem v σ (hcore.1 τ hτ) hExtract) (h.symm ▸ hxσ)

private theorem g2_link_edge_face_mem {K : Triangulation}
    (hcore : ClosedTriangulationCore K) (v : Nat) (e : LinkEdge)
    (he : e ∈ vertexLinkEdges K hcore v) :
    ({v,e.lo,e.hi} : Finset Nat) ∈ g2ActualFaces K := by
  have hrep := (mem_vertexLinkEdges_iff K hcore v e).1 he
  have hc := e.RepresentedAt_center_ne K hcore v hrep
  obtain ⟨σ, hσ, heσ⟩ := hrep
  obtain ⟨τ, hτ, hExtract⟩ := (mem_vertexLinkTriangles_iff K v σ).1 hσ
  obtain ⟨hv, hlo, hhi⟩ := (τ.linkTriangleAt?_edge_iff v σ e hExtract hc.1.symm hc.2.symm).1 heσ
  apply (g2_mem_actualFaces_iff K _).2
  refine ⟨Finset.card_eq_three.mpr ⟨v,e.lo,e.hi,hc.1,hc.2,e.sorted.ne,rfl⟩, τ,hτ,?_⟩
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)

/-- The actual incidence sums are equal by a bijection, not merely modulo
an assumed link-cycle relation. -/
theorem g2_face_cycle_restriction_boundary_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K) (v : Nat)
    (S : Finset Nat → ZMod 2) (x : VertexLinkMod2Vertex K v) :
    vertexLinkMod2BoundaryOne K hcore v
      (fun e => S {v,e.1.lo,e.1.hi}) x =
      ∑ f ∈ (g2ActualFaces K).filter (fun f => v ∈ f ∧ x.1 ∈ f), S f := by
  classical
  let E := (vertexLinkEdges K hcore v).toFinset
  let A := E.filter (fun e => x.1 = e.lo ∨ x.1 = e.hi)
  let F := (g2ActualFaces K).filter (fun f => v ∈ f ∧ x.1 ∈ f)
  have hvx := g2_link_vertex_ne_center hcore (List.mem_toFinset.mp x.2)
  simp only [vertexLinkMod2BoundaryOne, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, vertexLinkMod2BoundaryOneMatrix]
  change (∑ e : ↥E, (if x.1 = e.1.lo ∨ x.1 = e.1.hi then 1 else 0) *
      S {v,e.1.lo,e.1.hi}) = ∑ f ∈ F, S f
  rw [Finset.univ_eq_attach E, Finset.sum_attach E (fun e : LinkEdge =>
    (if x.1 = e.lo ∨ x.1 = e.hi then 1 else 0) * S {v,e.lo,e.hi})]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  change (∑ e ∈ A, S {v,e.lo,e.hi}) = ∑ f ∈ F, S f
  refine Finset.sum_bij (fun e _ => ({v,e.lo,e.hi} : Finset Nat)) ?_ ?_ ?_ ?_
  · intro e he
    have h := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨g2_link_edge_face_mem hcore v e (List.mem_toFinset.mp h.1), ?_⟩
    refine ⟨by simp, ?_⟩
    rcases h.2 with h | h <;> simp [h]
  · intro e he d hd heq
    have he' := (mem_vertexLinkEdges_iff K hcore v e).1
      (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
    have hd' := (mem_vertexLinkEdges_iff K hcore v d).1
      (List.mem_toFinset.mp (Finset.mem_filter.mp hd).1)
    have hce := e.RepresentedAt_center_ne K hcore v he'
    have hcd := d.RepresentedAt_center_ne K hcore v hd'
    have hp : ({e.lo,e.hi} : Finset Nat) = {d.lo,d.hi} := by
      have h := congrArg (fun f : Finset Nat => f.erase v) heq
      have hen : v ∉ ({e.lo,e.hi} : Finset Nat) := by simp [hce.1, hce.2]
      have hdn : v ∉ ({d.lo,d.hi} : Finset Nat) := by simp [hcd.1, hcd.2]
      change (insert v ({e.lo,e.hi} : Finset Nat)).erase v =
        (insert v ({d.lo,d.hi} : Finset Nat)).erase v at h
      rw [Finset.erase_insert hen, Finset.erase_insert hdn] at h
      exact h
    have hl : e.lo = d.lo ∨ e.lo = d.hi := by
      have h : e.lo ∈ ({d.lo,d.hi} : Finset Nat) := by rw [← hp]; simp
      simpa using h
    have hh : e.hi = d.lo ∨ e.hi = d.hi := by
      have h : e.hi ∈ ({d.lo,d.hi} : Finset Nat) := by rw [← hp]; simp
      simpa using h
    have hle := e.sorted
    have hld := d.sorted
    have hlo : e.lo = d.lo := by omega
    have hhi : e.hi = d.hi := by omega
    cases e; cases d; simp_all
  · intro f hf
    have h := Finset.mem_filter.mp hf
    obtain ⟨hcard, τ, hτ, hsub⟩ := (g2_mem_actualFaces_iff K f).1 h.1
    have htwo : (f.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem h.2.1, hcard]
    obtain ⟨a,b,hab,hpair⟩ := Finset.card_eq_two.mp htwo
    have ha : a ∈ f.erase v := by rw [hpair]; simp
    have hb : b ∈ f.erase v := by rw [hpair]; simp
    have hav := (Finset.mem_erase.mp ha).1
    have hbv := (Finset.mem_erase.mp hb).1
    have hvτ := List.mem_toFinset.mp (hsub h.2.1)
    have haτ := List.mem_toFinset.mp (hsub (Finset.mem_erase.mp ha).2)
    have hbτ := List.mem_toFinset.mp (hsub (Finset.mem_erase.mp hb).2)
    obtain ⟨σ,hσ,hExtract⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
    let e := LinkEdge.ofDistinct a b hab
    have heσ : e.InTriangle σ := LinkEdge.ofDistinct_inTriangle σ a b hab
      ((τ.mem_linkTriangleAt?_iff v a σ hExtract hav).2 haτ)
      ((τ.mem_linkTriangleAt?_iff v b σ hExtract hbv).2 hbτ)
    have he : e ∈ vertexLinkEdges K hcore v :=
      (mem_vertexLinkEdges_iff K hcore v e).2 ⟨σ,hσ,heσ⟩
    have hxErase : x.1 ∈ f.erase v := Finset.mem_erase.mpr ⟨hvx.symm,h.2.2⟩
    rw [hpair] at hxErase
    have hxAB : x.1 = a ∨ x.1 = b := by simpa using hxErase
    have hxE : x.1 = e.lo ∨ x.1 = e.hi :=
      (LinkEdge.incident_ofDistinct_iff a b x.1 hab).2 hxAB
    refine ⟨e,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hxE⟩,?_⟩
    change insert v ({e.lo,e.hi} : Finset Nat) = f
    rw [show ({e.lo,e.hi} : Finset Nat) = {a,b} from g2_pair_ofDistinct a b hab,
      ← hpair, Finset.insert_erase h.2.1]
  · intro e he
    rfl

/-- A genuine ambient face 2-cycle restricts to a genuine link 1-cycle. -/
theorem g2_face_cycle_restricts_to_link_cycle_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K) (v : Nat)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    (fun e : VertexLinkMod2Edge K hcore v => S {v,e.1.lo,e.1.hi}) ∈
      LinearMap.ker (vertexLinkMod2BoundaryOne K hcore v) := by
  apply LinearMap.mem_ker.mpr
  funext x
  change vertexLinkMod2BoundaryOne K hcore v (fun e => S {v,e.1.lo,e.1.hi}) x = 0
  rw [g2_face_cycle_restriction_boundary_candidate hcore v S x]
  exact hS v x.1 (g2_link_vertex_ne_center hcore (List.mem_toFinset.mp x.2))

/-- Local potentials now exist for every vertex of an actual ambient 2-cycle. -/
theorem g2_local_tet_potential_of_face_cycle_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    {v : Nat} (hv : v ∈ vertexSupport K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ B : Tet → ZMod 2, ∀ (e : VertexLinkMod2Edge K hcore v) (τ ρ : Tet),
      τ ∈ K.tets → ρ ∈ K.tets → τ ≠ ρ →
      v ∈ τ.verts → e.1.lo ∈ τ.verts → e.1.hi ∈ τ.verts →
      v ∈ ρ.verts → e.1.lo ∈ ρ.verts → e.1.hi ∈ ρ.verts →
      B τ + B ρ = S {v,e.1.lo,e.1.hi} :=
  g2_local_tet_potential_of_link_cycle_candidate hcore hM hv
    (fun e => S {v,e.1.lo,e.1.hi})
    (g2_face_cycle_restricts_to_link_cycle_candidate hcore v S hS)

#print axioms g2_mem_actualFaces_iff
#print axioms g2_face_cycle_restriction_boundary_candidate
#print axioms g2_face_cycle_restricts_to_link_cycle_candidate
#print axioms g2_local_tet_potential_of_face_cycle_candidate
end Poincare


/-!
Actual edge-star transition weights, using verified ambient face-cycle
restriction and the repository's raw vertex-link star connectedness.
Append after G2FaceCycleRestrictionCandidate.lean, with initial import
Poincare.TriangulationTopologicalManifoldVertexLinkStarConnectedness.
Parent: ab546290a9a32a1911d11cae386ea7fe817d7132. Lean NOT_RUN.
No global simple connectivity is used in this file.
-/
namespace Poincare

/-- Local face equation written directly on ambient vertex triples. -/
def g2LocalFacePotentials (K : Triangulation) (S : Finset Nat → ZMod 2)
    (b : Nat → Tet → ZMod 2) : Prop :=
  ∀ v x y : Nat, v ≠ x → v ≠ y → x ≠ y →
    ∀ τ ρ : Tet, τ ∈ K.tets → ρ ∈ K.tets → τ ≠ ρ →
    v ∈ τ.verts → x ∈ τ.verts → y ∈ τ.verts →
    v ∈ ρ.verts → x ∈ ρ.verts → y ∈ ρ.verts →
    b v τ + b v ρ = S {v,x,y}

/-- Simultaneously choose the verified local potentials at all vertices. -/
theorem g2_local_face_potentials_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ b : Nat → Tet → ZMod 2, g2LocalFacePotentials K S b := by
  classical
  let b (v : Nat) : Tet → ZMod 2 :=
    if hv : v ∈ vertexSupport K then
      Classical.choose (g2_local_tet_potential_of_face_cycle_candidate hcore hM hv S hS)
    else fun _ => 0
  refine ⟨b, ?_⟩
  intro v x y hvx hvy hxy τ ρ hτ hρ hne hvτ hxτ hyτ hvρ hxρ hyρ
  have hv : v ∈ vertexSupport K := (mem_vertexSupport_iff K v).2 (by
    unfold allVerts
    exact List.mem_flatMap.mpr ⟨τ,hτ,hvτ⟩)
  obtain ⟨σ,hσ,hExtract⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
  let e := LinkEdge.ofDistinct x y hxy
  have heσ : e.InTriangle σ := LinkEdge.ofDistinct_inTriangle σ x y hxy
    ((τ.mem_linkTriangleAt?_iff v x σ hExtract hvx.symm).2 hxτ)
    ((τ.mem_linkTriangleAt?_iff v y σ hExtract hvy.symm).2 hyτ)
  have he : e ∈ vertexLinkEdges K hcore v :=
    (mem_vertexLinkEdges_iff K hcore v e).2 ⟨σ,hσ,heσ⟩
  let E : VertexLinkMod2Edge K hcore v := ⟨e,List.mem_toFinset.mpr he⟩
  have hp : ({e.lo,e.hi} : Finset Nat) = {x,y} := g2_pair_ofDistinct x y hxy
  have hlo : e.lo = x ∨ e.lo = y := by
    have h : e.lo ∈ ({x,y} : Finset Nat) := by rw [← hp]; simp
    simpa using h
  have hhi : e.hi = x ∨ e.hi = y := by
    have h : e.hi ∈ ({x,y} : Finset Nat) := by rw [← hp]; simp
    simpa using h
  have hface : ({v,e.lo,e.hi} : Finset Nat) = {v,x,y} :=
    congrArg (insert v) hp
  have hh := Classical.choose_spec
    (g2_local_tet_potential_of_face_cycle_candidate hcore hM hv S hS) E τ ρ hτ hρ hne
    hvτ (hlo.elim (fun h => h.symm ▸ hxτ) (fun h => h.symm ▸ hyτ))
    (hhi.elim (fun h => h.symm ▸ hxτ) (fun h => h.symm ▸ hyτ))
    hvρ (hlo.elim (fun h => h.symm ▸ hxρ) (fun h => h.symm ▸ hyρ))
    (hhi.elim (fun h => h.symm ▸ hxρ) (fun h => h.symm ▸ hyρ))
  change _ + _ = S {v,e.lo,e.hi} at hh
  rw [hface] at hh
  simpa only [b, dif_pos hv] using hh

/-- Transition sums are independent of the actual tetrahedron containing
an edge; the path used is the raw star path preserving that edge. -/
theorem g2_edge_star_transition_invariant_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (S : Finset Nat → ZMod 2) (b : Nat → Tet → ZMod 2)
    (hb : g2LocalFacePotentials K S b)
    {v x : Nat} (hvx : v ≠ x) {τ ρ : Tet}
    (hτ : τ ∈ K.tets) (hρ : ρ ∈ K.tets)
    (hvτ : v ∈ τ.verts) (hxτ : x ∈ τ.verts)
    (hvρ : v ∈ ρ.verts) (hxρ : x ∈ ρ.verts) :
    b v τ + b x τ = b v ρ + b x ρ := by
  classical
  obtain ⟨σ,hσ,hτσ⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
  obtain ⟨η,hη,hρη⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v ρ hρ hvρ
  have hxσ := (τ.mem_linkTriangleAt?_iff v x σ hτσ hvx.symm).2 hxτ
  have hxη := (ρ.mem_linkTriangleAt?_iff v x η hρη hvx.symm).2 hxρ
  have hrep : VertexLinkVertexRepresented K v x := ⟨σ,hσ,hxσ⟩
  let lift (s : LinkTriangle) : Tet :=
    if hs : s ∈ vertexLinkTriangles K v then
      Classical.choose ((mem_vertexLinkTriangles_iff K v s).1 hs)
    else τ
  have hlift (s : LinkTriangle) (hs : s ∈ vertexLinkTriangles K v) :
      lift s ∈ K.tets ∧ (lift s).linkTriangleAt? v = some s := by
    simpa only [lift, dif_pos hs] using
      (Classical.choose_spec ((mem_vertexLinkTriangles_iff K v s).1 hs))
  have hτσ' : lift σ = τ :=
    g2_link_extraction_injective_candidate hcore (hlift σ hσ).1 hτ (hlift σ hσ).2 hτσ
  have hρη' : lift η = ρ :=
    g2_link_extraction_injective_candidate hcore (hlift η hη).1 hρ (hlift η hη).2 hρη
  let F (s : LinkTriangle) := b v (lift s) + b x (lift s)
  have hstep {s t : LinkTriangle} (hst : VertexLinkStarAdjacent K v x s t) : F s = F t := by
    obtain ⟨hs,ht,y,hyx,hys,hyt⟩ := hst
    have hs' := (mem_vertexLinkStarTriangles_iff K v x s).1 hs
    have ht' := (mem_vertexLinkStarTriangles_iff K v x t).1 ht
    have hls := hlift s hs'.1
    have hlt := hlift t ht'.1
    have hvls : v ∈ (lift s).verts := by
      rw [← (lift s).linkTriangleAt?_isSome_iff v]
      simp [hls.2]
    have hvlt : v ∈ (lift t).verts := by
      rw [← (lift t).linkTriangleAt?_isSome_iff v]
      simp [hlt.2]
    have hyv : y ≠ v := by
      intro h
      exact ((lift s).linkTriangleAt?_vertex_not_mem v s (hcore.1 _ hls.1) hls.2) (h ▸ hys)
    have hxls := ((lift s).mem_linkTriangleAt?_iff v x s hls.2 hvx.symm).1 hs'.2
    have hxlt := ((lift t).mem_linkTriangleAt?_iff v x t hlt.2 hvx.symm).1 ht'.2
    have hyls := ((lift s).mem_linkTriangleAt?_iff v y s hls.2 hyv).1 hys
    have hylt := ((lift t).mem_linkTriangleAt?_iff v y t hlt.2 hyv).1 hyt
    by_cases heq : lift s = lift t
    · simp only [F, heq]
    have h1 := hb v x y hvx hyv.symm hyx.symm (lift s) (lift t)
      hls.1 hlt.1 heq hvls hxls hyls hvlt hxlt hylt
    have h2 := hb x v y hvx.symm hyx.symm hyv.symm (lift s) (lift t)
      hls.1 hlt.1 heq hxls hvls hyls hxlt hvlt hylt
    have hface : ({x,v,y} : Finset Nat) = {v,x,y} := by
      ext z; simp [or_left_comm, or_comm, or_assoc]
    rw [hface] at h2
    have hz : F s + F t = 0 := by
      change (b v (lift s) + b x (lift s)) + (b v (lift t) + b x (lift t)) = 0
      calc
        _ = (b v (lift s) + b v (lift t)) + (b x (lift s) + b x (lift t)) := by abel
        _ = 0 := by rw [h1,h2,CharTwo.add_self_eq_zero]
    calc
      F s = F s + (F t + F t) := by rw [CharTwo.add_self_eq_zero,add_zero]
      _ = (F s + F t) + F t := by abel
      _ = F t := by rw [hz,zero_add]
  have hp := vertexLinkStarConnected_of_topologicalThreeManifold K hcore hM hrep σ
    ((mem_vertexLinkStarTriangles_iff K v x σ).2 ⟨hσ,hxσ⟩) η
    ((mem_vertexLinkStarTriangles_iff K v x η).2 ⟨hη,hxη⟩)
  have hF : F σ = F η := Relation.ReflTransGen.trans_induction_on
    (motive := fun {a c} _ => F a = F c) hp
    (fun _ => rfl) (fun h => hstep h) (fun _ _ ih₁ ih₂ => ih₁.trans ih₂)
  simpa only [F,hτσ',hρη'] using hF

/-- The edge-star transition sums give a genuine ambient primal cocycle,
with its local potential formula on every represented pair. -/
theorem g2_face_cycle_transition_cocycle_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ (b : Nat → Tet → ZMod 2) (w : Nat → Nat → ZMod 2),
      g2LocalFacePotentials K S b ∧
      (∀ v, w v v = 0) ∧ (∀ v x, w v x = w x v) ∧
      (∀ τ ∈ K.tets, ∀ v x, v ∈ τ.verts → x ∈ τ.verts →
        w v x = b v τ + b x τ) ∧
      (∀ τ ∈ K.tets, ∀ v x y, v ∈ τ.verts → x ∈ τ.verts → y ∈ τ.verts →
        w v x + w x y + w y v = 0) := by
  classical
  obtain ⟨b,hb⟩ := g2_local_face_potentials_candidate hcore hM S hS
  let C (v x : Nat) : Prop := ∃ τ ∈ K.tets, v ∈ τ.verts ∧ x ∈ τ.verts
  let w (v x : Nat) : ZMod 2 := if h : C v x then
    b v (Classical.choose h) + b x (Classical.choose h) else 0
  have hw (τ : Tet) (hτ : τ ∈ K.tets) (v x : Nat)
      (hv : v ∈ τ.verts) (hx : x ∈ τ.verts) : w v x = b v τ + b x τ := by
    have h : C v x := ⟨τ,hτ,hv,hx⟩
    simp only [w,dif_pos h]
    by_cases hvx : v = x
    · subst x; simp only [CharTwo.add_self_eq_zero]
    · have hc := Classical.choose_spec h
      exact g2_edge_star_transition_invariant_candidate hcore hM S b hb hvx
        hc.1 hτ hc.2.1 hc.2.2 hv hx
  refine ⟨b,w,hb,?_,?_,hw,?_⟩
  · intro v
    by_cases h : C v v
    · obtain ⟨τ,hτ,hv,_⟩ := h
      rw [hw τ hτ v v hv hv,CharTwo.add_self_eq_zero]
    · simp only [w,dif_neg h]
  · intro v x
    by_cases h : C v x
    · obtain ⟨τ,hτ,hv,hx⟩ := h
      rw [hw τ hτ v x hv hx,hw τ hτ x v hx hv,add_comm]
    · have h' : ¬ C x v := by
        rintro ⟨τ,hτ,hx,hv⟩
        exact h ⟨τ,hτ,hv,hx⟩
      simp only [w,dif_neg h,dif_neg h']
  · intro τ hτ v x y hv hx hy
    rw [hw τ hτ v x hv hx,hw τ hτ x y hx hy,hw τ hτ y v hy hv]
    calc
      _ = (b v τ + b v τ) + (b x τ + b x τ) + (b y τ + b y τ) := by abel
      _ = 0 := by simp only [CharTwo.add_self_eq_zero,add_zero]

#print axioms g2_local_face_potentials_candidate
#print axioms g2_edge_star_transition_invariant_candidate
#print axioms g2_face_cycle_transition_cocycle_candidate
end Poincare



namespace Poincare

/-- A single ambient tetrahedron potential realizes every actual common
face coefficient, without any auxiliary local cycle hypothesis. -/
theorem g2_global_face_potential_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ B : Tet → ZMod 2, ∀ v x y : Nat, v ≠ x → v ≠ y → x ≠ y →
      ∀ τ ρ : Tet, τ ∈ K.tets → ρ ∈ K.tets → τ ≠ ρ →
      v ∈ τ.verts → x ∈ τ.verts → y ∈ τ.verts →
      v ∈ ρ.verts → x ∈ ρ.verts → y ∈ ρ.verts →
      B τ + B ρ = S {v,x,y} := by
  obtain ⟨b,w,hb,hzero,hsym,hw,htri⟩ :=
    g2_face_cycle_transition_cocycle_candidate hcore hM S hS
  obtain ⟨A,hA⟩ := g2_ambient_cocycle_exact_candidate hSC w hzero hsym htri
  let B (t : Tet) : ZMod 2 := b t.v0 t + A t.v0
  have hB (t : Tet) (ht : t ∈ K.tets) (v : Nat) (hv : v ∈ t.verts) :
      B t = b v t + A v := by
    have h0 : t.v0 ∈ t.verts := by simp [Tet.verts]
    have he : b t.v0 t + b v t = A t.v0 + A v :=
      (hw t ht t.v0 v h0 hv).symm.trans (hA t ht t.v0 v h0 hv)
    have hz : B t + (b v t + A v) = 0 := by
      change (b t.v0 t + A t.v0) + (b v t + A v) = 0
      calc
        _ = (b t.v0 t + b v t) + (A t.v0 + A v) := by abel
        _ = 0 := by rw [he,CharTwo.add_self_eq_zero]
    calc
      B t = B t + ((b v t + A v) + (b v t + A v)) := by
        rw [CharTwo.add_self_eq_zero,add_zero]
      _ = (B t + (b v t + A v)) + (b v t + A v) := by abel
      _ = b v t + A v := by rw [hz,zero_add]
  refine ⟨B,?_⟩
  intro v x y hvx hvy hxy τ ρ hτ hρ hne hvτ hxτ hyτ hvρ hxρ hyρ
  rw [hB τ hτ v hvτ,hB ρ hρ v hvρ]
  calc
    _ = (b v τ + b v ρ) + (A v + A v) := by abel
    _ = S {v,x,y} := by
      rw [hb v x y hvx hvy hxy τ ρ hτ hρ hne hvτ hxτ hyτ hvρ hxρ hyρ,
        CharTwo.add_self_eq_zero,add_zero]

/-- Coefficient of the ordinary simplicial tetrahedron boundary at an
unordered face support. The core hypothesis excludes duplicate tetrahedra. -/
def g2ActualTetBoundary (K : Triangulation) (B : Tet → ZMod 2)
    (f : Finset Nat) : ZMod 2 :=
  ((K.tets.filter (fun t => decide (f ⊆ t.verts.toFinset))).map B).sum

/-- Classification-free mod-two face homology closure on a simply
connected closed triangulated topological three-manifold. -/
theorem g2_actual_face_cycle_is_boundary_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (S : Finset Nat → ZMod 2) (hS : g2ActualFaceCycle K S) :
    ∃ B : Tet → ZMod 2, ∀ f ∈ g2ActualFaces K,
      g2ActualTetBoundary K B f = S f := by
  obtain ⟨B,hB⟩ := g2_global_face_potential_candidate hcore hM hSC S hS
  refine ⟨B,?_⟩
  intro f hf
  obtain ⟨hc,t,ht,hsub⟩ := (g2_mem_actualFaces_iff K f).1 hf
  obtain ⟨v,x,y,hvx,hvy,hxy,hfEq⟩ := Finset.card_eq_three.mp hc
  subst f
  have hnodup : [v,x,y].Nodup := by simp [hvx,hvy,hxy]
  have hv : v ∈ t.verts := List.mem_toFinset.mp (hsub (by simp))
  have hx : x ∈ t.verts := List.mem_toFinset.mp (hsub (by simp))
  have hy : y ∈ t.verts := List.mem_toFinset.mp (hsub (by simp))
  let incident := K.tets.filter (fun τ => v ∈ τ.verts ∧ x ∈ τ.verts ∧ y ∈ τ.verts)
  have hlength : incident.length = 2 := hcore.2.2 v x y hnodup ⟨t,ht,hv,hx,hy⟩
  have hpairwise : incident.Pairwise (fun τ ρ => ¬ SameTetVertices τ ρ) :=
    hcore.2.1.filter _
  have hfilter (τ : Tet) :
      ({v,x,y} : Finset Nat) ⊆ τ.verts.toFinset ↔
      v ∈ τ.verts ∧ x ∈ τ.verts ∧ y ∈ τ.verts := by
    simp [Finset.insert_subset_iff]
  have hboundary : g2ActualTetBoundary K B {v,x,y} = (incident.map B).sum := by
    simp only [g2ActualTetBoundary,hfilter,incident]
  rw [hboundary]
  cases hincident : incident with
  | nil => simp [hincident] at hlength
  | cons τ tail =>
    cases htail : tail with
    | nil => simp [hincident,htail] at hlength
    | cons ρ rest =>
      have hrest : rest = [] := by simpa [hincident,htail] using hlength
      subst rest
      simp only [hincident,htail,List.pairwise_cons,List.mem_singleton,forall_eq] at hpairwise
      have hne : τ ≠ ρ := by
        intro he
        subst ρ
        exact hpairwise.1 (fun a => Iff.rfl)
      have hτData : τ ∈ K.tets ∧ (v ∈ τ.verts ∧ x ∈ τ.verts ∧ y ∈ τ.verts) := by
        simpa [incident] using (show τ ∈ incident by simp [hincident,htail])
      have hρData : ρ ∈ K.tets ∧ (v ∈ ρ.verts ∧ x ∈ ρ.verts ∧ y ∈ ρ.verts) := by
        simpa [incident] using (show ρ ∈ incident by simp [hincident,htail])
      simpa [htail] using hB v x y hvx hvy hxy τ ρ hτData.1 hρData.1 hne
        hτData.2.1 hτData.2.2.1 hτData.2.2.2
        hρData.2.1 hρData.2.2.1 hρData.2.2.2

#print axioms g2_global_face_potential_candidate
#print axioms g2_actual_face_cycle_is_boundary_candidate
end Poincare


/-!
Reentry integration at parent 58fa12c00338d314ba4c4d1fbdc5ac83a66a00ae.
Append after G2GlobalParityCandidate.lean with the additional initial import
Poincare.GlobalMove32WitnessedSourceFaceReentry.
NOT_RUN: kernel verification required. This uses the actual common-face
potential theorem, not a new dual-CW comparison or an assumed separation.
-/
namespace Poincare
open scoped BigOperators

/-- Four formal triangular faces of a tetrahedral boundary. -/
def g2ReentrySphere (a b c q : Nat) (f : Finset Nat) : ZMod 2 :=
  (if f = {a,b,c} then 1 else 0) + (if f = {a,b,q} then 1 else 0) +
  (if f = {a,c,q} then 1 else 0) + (if f = {b,c,q} then 1 else 0)

/-- The four-face chain is an actual ambient cycle whenever its four
faces are represented. No ambient tetrahedron on these labels is assumed. -/
theorem g2_reentry_sphere_cycle_candidate
    {K : Triangulation} (a b c q : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (haq : a ≠ q)
    (hbc : b ≠ c) (hbq : b ≠ q) (hcq : c ≠ q)
    (h0 : ({a,b,c} : Finset Nat) ∈ g2ActualFaces K)
    (h1 : ({a,b,q} : Finset Nat) ∈ g2ActualFaces K)
    (h2 : ({a,c,q} : Finset Nat) ∈ g2ActualFaces K)
    (h3 : ({b,c,q} : Finset Nat) ∈ g2ActualFaces K) :
    g2ActualFaceCycle K (g2ReentrySphere a b c q) := by
  intro v x hvx
  simp only [g2ReentrySphere, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_filter, h0,h1,h2,h3,true_and,Finset.mem_insert,Finset.mem_singleton]
  have hcases (z : Nat) : z = a ∨ z = b ∨ z = c ∨ z = q ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ q) := by tauto
  rcases hcases v with rfl | rfl | rfl | rfl | hvout <;>
    rcases hcases x with rfl | rfl | rfl | rfl | hxout <;>
    simp_all [eq_comm, CharTwo.add_self_eq_zero]

private theorem g2_reentry_sphere_marked (a b c q : Nat)
    (haq : a ≠ q) (hbq : b ≠ q) (hcq : c ≠ q) :
    g2ReentrySphere a b c q {a,b,c} = 1 := by
  have hn : q ∉ ({a,b,c} : Finset Nat) := by
    simp [haq.symm,hbq.symm,hcq.symm]
  have h1 : ({a,b,c} : Finset Nat) ≠ {a,b,q} := by
    intro h; exact hn (h.symm ▸ (show q ∈ ({a,b,q} : Finset Nat) by simp))
  have h2 : ({a,b,c} : Finset Nat) ≠ {a,c,q} := by
    intro h; exact hn (h.symm ▸ (show q ∈ ({a,c,q} : Finset Nat) by simp))
  have h3 : ({a,b,c} : Finset Nat) ≠ {b,c,q} := by
    intro h; exact hn (h.symm ▸ (show q ∈ ({b,c,q} : Finset Nat) by simp))
  simp [g2ReentrySphere,h1,h2,h3]

private theorem g2_reentry_sphere_zero_at_external (a b c q z u w : Nat)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzq : z ≠ q) :
    g2ReentrySphere a b c q {z,u,w} = 0 := by
  have hz : z ∈ ({z,u,w} : Finset Nat) := by simp
  have h1 : ({z,u,w} : Finset Nat) ≠ {a,b,c} := by
    intro h; rw [h] at hz; simp [hza,hzb,hzc] at hz
  have h2 : ({z,u,w} : Finset Nat) ≠ {a,b,q} := by
    intro h; rw [h] at hz; simp [hza,hzb,hzq] at hz
  have h3 : ({z,u,w} : Finset Nat) ≠ {a,c,q} := by
    intro h; rw [h] at hz; simp [hza,hzc,hzq] at hz
  have h4 : ({z,u,w} : Finset Nat) ≠ {b,c,q} := by
    intro h; rw [h] at hz; simp [hzb,hzc,hzq] at hz
  simp [g2ReentrySphere,h1,h2,h3,h4]

-- Same extraction as the existing private sharesEdge_exists_linkEdge in
-- VertexLinkMod2BoundaryTwoRank.lean; repeated here to keep the interface local.
private theorem g2_reentry_shared_link_edge
    {σ ρ : LinkTriangle} (h : σ.SharesEdge ρ) :
    ∃ e : LinkEdge, e.InTriangle σ ∧ e.InTriangle ρ := by
  unfold LinkTriangle.SharesEdge LinkTriangle.commonVertexCount at h
  let l := σ.verts.eraseDups.filter (fun x => ρ.verts.contains x)
  have hl : 2 ≤ l.length := h
  obtain ⟨a, b, t, heq⟩ : ∃ a b t, l = a :: b :: t := by
    cases hlst : l with
    | nil => simp [hlst] at hl
    | cons a l =>
      cases hlst2 : l with
      | nil => simp [hlst, hlst2] at hl
      | cons b t => exact ⟨a, b, t, rfl⟩
  have hab : a ≠ b := by
    have hn : l.Nodup := (eraseDups_nodup_nat σ.verts).filter _
    rw [heq] at hn
    simp_all
  let e := LinkEdge.ofDistinct a b hab
  refine ⟨e, LinkEdge.ofDistinct_inTriangle σ a b hab ?_ ?_,
    LinkEdge.ofDistinct_inTriangle ρ a b hab ?_ ?_⟩
  · have hm : a ∈ l := by rw [heq]; simp
    exact List.mem_eraseDups.1 (List.mem_filter.1 hm).1
  · have hm : b ∈ l := by rw [heq]; simp
    exact List.mem_eraseDups.1 (List.mem_filter.1 hm).1
  · have hm : a ∈ l := by rw [heq]; simp
    simpa using (List.mem_filter.1 hm).2
  · have hm : b ∈ l := by rw [heq]; simp
    simpa using (List.mem_filter.1 hm).2

/-- A common-face potential is constant throughout the star of any
vertex on whose incident triangles the face chain has zero coefficient. -/
theorem g2_reentry_potential_constant_star_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (S : Finset Nat → ZMod 2) (B : Tet → ZMod 2)
    (hB : g2LocalFacePotentials K S (fun _ => B))
    {v : Nat} (hzero : ∀ x y : Nat, S {v,x,y} = 0)
    {τ ρ : Tet} (hτ : τ ∈ K.tets) (hρ : ρ ∈ K.tets)
    (hvτ : v ∈ τ.verts) (hvρ : v ∈ ρ.verts) : B τ = B ρ := by
  classical
  have hv : v ∈ vertexSupport K := (mem_vertexSupport_iff K v).2 (by
    unfold allVerts
    exact List.mem_flatMap.mpr ⟨τ,hτ,hvτ⟩)
  obtain ⟨σ,hσ,hτσ⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v τ hτ hvτ
  obtain ⟨η,hη,hρη⟩ := exists_vertexLinkTriangle_of_tet_mem_of_vertex_mem K v ρ hρ hvρ
  let lift (s : LinkTriangle) : Tet :=
    if hs : s ∈ vertexLinkTriangles K v then
      Classical.choose ((mem_vertexLinkTriangles_iff K v s).1 hs)
    else τ
  have hlift (s : LinkTriangle) (hs : s ∈ vertexLinkTriangles K v) :
      lift s ∈ K.tets ∧ (lift s).linkTriangleAt? v = some s := by
    simpa only [lift,dif_pos hs] using
      (Classical.choose_spec ((mem_vertexLinkTriangles_iff K v s).1 hs))
  have hτσ' : lift σ = τ :=
    g2_link_extraction_injective_candidate hcore (hlift σ hσ).1 hτ (hlift σ hσ).2 hτσ
  have hρη' : lift η = ρ :=
    g2_link_extraction_injective_candidate hcore (hlift η hη).1 hρ (hlift η hη).2 hρη
  have hstep {s t : LinkTriangle} (hst : VertexLinkAdjacent K v s t) :
      B (lift s) = B (lift t) := by
    obtain ⟨hs,ht,hshare⟩ := hst
    obtain ⟨e,heS,heT⟩ := hshare.elim g2_reentry_shared_link_edge
      (fun h => by
        obtain ⟨e,heT,heS⟩ := g2_reentry_shared_link_edge h
        exact ⟨e,heS,heT⟩)
    have hrep : e.RepresentedAt K v := ⟨s,hs,heS⟩
    have hc := e.RepresentedAt_center_ne K hcore v hrep
    have hls := hlift s hs
    have hlt := hlift t ht
    obtain ⟨hvs,hxs,hys⟩ :=
      ((lift s).linkTriangleAt?_edge_iff v s e hls.2 hc.1.symm hc.2.symm).1 heS
    obtain ⟨hvt,hxt,hyt⟩ :=
      ((lift t).linkTriangleAt?_edge_iff v t e hlt.2 hc.1.symm hc.2.symm).1 heT
    by_cases heq : lift s = lift t
    · rw [heq]
    have hz : B (lift s) + B (lift t) = 0 := by
      have h := hB v e.lo e.hi hc.1 hc.2 e.sorted.ne (lift s) (lift t)
        hls.1 hlt.1 heq hvs hxs hys hvt hxt hyt
      exact h.trans (hzero e.lo e.hi)
    calc
      B (lift s) = B (lift s) + (B (lift t) + B (lift t)) := by
        rw [CharTwo.add_self_eq_zero,add_zero]
      _ = (B (lift s) + B (lift t)) + B (lift t) := by abel
      _ = B (lift t) := by rw [hz,zero_add]
  have hp := vertexLinkConnected_of_topologicalThreeManifold K hcore hM hv σ hσ η hη
  have he : B (lift σ) = B (lift η) := Relation.ReflTransGen.trans_induction_on
    (motive := fun {a c} _ => B (lift a) = B (lift c)) hp
    (fun _ => rfl) (fun h => hstep h) (fun _ _ ih₁ ih₂ => ih₁.trans ih₂)
  simpa only [hτσ',hρη'] using he

private theorem g2_reentry_face_mem {K : Triangulation} {a b c : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t : Tet} (ht : t ∈ K.tets) (ha : a ∈ t.verts) (hb : b ∈ t.verts)
    (hc : c ∈ t.verts) : ({a,b,c} : Finset Nat) ∈ g2ActualFaces K := by
  apply (g2_mem_actualFaces_iff K _).2
  refine ⟨Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩,t,ht,?_⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)

/-- Stronger raw obstruction: a nonself complementary edge across a
represented source face cannot exist, without assuming its incidence is three. -/
theorem g2_no_nonself_complement_edge_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (s : Move32Site) (hs : s.RealizedIn K)
    {τ ρ σ : Tet} {x y : Nat}
    (hτ : τ ∈ K.tets) (hρ : ρ ∈ K.tets) (hne : ¬ SameTetVertices τ ρ)
    (haτ : s.a ∈ τ.verts) (hbτ : s.b ∈ τ.verts) (hcτ : s.c ∈ τ.verts)
    (haρ : s.a ∈ ρ.verts) (hbρ : s.b ∈ ρ.verts) (hcρ : s.c ∈ ρ.verts)
    (hxτ : x ∈ τ.verts) (hxABC : x ∉ [s.a,s.b,s.c])
    (hyρ : y ∈ ρ.verts) (hyABC : y ∉ [s.a,s.b,s.c]) (hxy : x ≠ y)
    (hσ : σ ∈ K.tets) (hxσ : x ∈ σ.verts) (hyσ : y ∈ σ.verts)
    (hnonself : ¬ ((x = s.d ∧ y = s.e) ∨ (x = s.e ∧ y = s.d))) : False := by
  have hfive := hcore.move32Site_distinct s hs
  have hdistinct : s.a ≠ s.b ∧ s.a ≠ s.c ∧ s.b ≠ s.c ∧
      s.a ≠ s.d ∧ s.b ≠ s.d ∧ s.c ≠ s.d ∧
      s.a ≠ s.e ∧ s.b ≠ s.e ∧ s.c ≠ s.e ∧ s.d ≠ s.e := by
    simp at hfive
    tauto
  obtain ⟨hab,hac,hbc,had,hbd,hcd,hae,hbe,hce,hde⟩ := hdistinct
  have hq : ∃ q : Nat, (q = s.d ∨ q = s.e) ∧ x ≠ q ∧ y ≠ q := by
    by_cases hd : x = s.d ∨ y = s.d
    · by_cases he : x = s.e ∨ y = s.e
      · rcases hd with hd | hd <;> rcases he with he | he <;> aesop
      · exact ⟨s.e,Or.inr rfl,fun h => he (Or.inl h),fun h => he (Or.inr h)⟩
    · exact ⟨s.d,Or.inl rfl,fun h => hd (Or.inl h),fun h => hd (Or.inr h)⟩
  obtain ⟨q,hq,hxq,hyq⟩ := hq
  have haq : s.a ≠ q := hq.elim (fun h => h.symm ▸ had) (fun h => h.symm ▸ hae)
  have hbq : s.b ≠ q := hq.elim (fun h => h.symm ▸ hbd) (fun h => h.symm ▸ hbe)
  have hcq : s.c ≠ q := hq.elim (fun h => h.symm ▸ hcd) (fun h => h.symm ▸ hce)
  obtain ⟨⟨t0,ht0,he0⟩,⟨t1,ht1,he1⟩,⟨t2,ht2,he2⟩⟩ := hs
  have h0 := g2_reentry_face_mem hab hac hbc hτ haτ hbτ hcτ
  have h1 := g2_reentry_face_mem hab haq hbq ht0
    ((he0 s.a).2 (by simp [Move32Site.targetTet₀,Tet.verts]))
    ((he0 s.b).2 (by simp [Move32Site.targetTet₀,Tet.verts]))
    ((he0 q).2 (by simp [Move32Site.targetTet₀,Tet.verts]; tauto))
  have h2 := g2_reentry_face_mem hac haq hcq ht1
    ((he1 s.a).2 (by simp [Move32Site.targetTet₁,Tet.verts]))
    ((he1 s.c).2 (by simp [Move32Site.targetTet₁,Tet.verts]))
    ((he1 q).2 (by simp [Move32Site.targetTet₁,Tet.verts]; tauto))
  have h3 := g2_reentry_face_mem hbc hbq hcq ht2
    ((he2 s.b).2 (by simp [Move32Site.targetTet₂,Tet.verts]))
    ((he2 s.c).2 (by simp [Move32Site.targetTet₂,Tet.verts]))
    ((he2 q).2 (by simp [Move32Site.targetTet₂,Tet.verts]; tauto))
  let S := g2ReentrySphere s.a s.b s.c q
  have hS : g2ActualFaceCycle K S :=
    g2_reentry_sphere_cycle_candidate s.a s.b s.c q hab hac haq hbc hbq hcq h0 h1 h2 h3
  obtain ⟨B,hB⟩ := g2_global_face_potential_candidate hcore hM hSC S hS
  have hlocal : g2LocalFacePotentials K S (fun _ => B) := hB
  have hzeroX : ∀ u w : Nat, S {x,u,w} = 0 := by
    intro u w
    have h : x ≠ s.a ∧ x ≠ s.b ∧ x ≠ s.c := by simpa using hxABC
    exact g2_reentry_sphere_zero_at_external s.a s.b s.c q x u w h.1 h.2.1 h.2.2 hxq
  have hzeroY : ∀ u w : Nat, S {y,u,w} = 0 := by
    intro u w
    have h : y ≠ s.a ∧ y ≠ s.b ∧ y ≠ s.c := by simpa using hyABC
    exact g2_reentry_sphere_zero_at_external s.a s.b s.c q y u w h.1 h.2.1 h.2.2 hyq
  have hτσ := g2_reentry_potential_constant_star_candidate hcore hM S B hlocal
    hzeroX hτ hσ hxτ hxσ
  have hσρ := g2_reentry_potential_constant_star_candidate hcore hM S B hlocal
    hzeroY hσ hρ hyσ hyρ
  have hτρ : τ ≠ ρ := by
    intro he; subst ρ; exact hne (fun _ => Iff.rfl)
  have hodd := hB s.a s.b s.c hab hac hbc τ ρ hτ hρ hτρ haτ hbτ hcτ haρ hbρ hcρ
  have hmark : S {s.a,s.b,s.c} = 1 := g2_reentry_sphere_marked s.a s.b s.c q haq hbq hcq
  rw [hτσ.trans hσρ,CharTwo.add_self_eq_zero,hmark] at hodd
  exact zero_ne_one hodd

/-- Actual witnessed reentry is impossible in the simply connected manifold
branch. In particular no repeated witnessed reentry is required. -/
theorem g2_no_witnessed_reentry_candidate
    {K : Triangulation} (hcore : ClosedTriangulationCore K)
    (hM : TriangulationRealizationIsClosedConnectedTopologicalThreeManifold K)
    (hSC : TriangulationRealizationSimplyConnected K)
    (s t : Move32Site) (hs : s.RealizedIn K) :
    ¬ Move32SourceFaceWitnessedReentry K s t := by
  rintro ⟨τ,ρ,x,y,σ,hτ,hρ,hne,haτ,hbτ,hcτ,haρ,hbρ,hcρ,hxτ,hxABC,
    hyρ,hyABC,hxy,hσ,hxσ,hyσ,hnonself,_hd,_he,_hrealized,_hthree,_hobs⟩
  exact g2_no_nonself_complement_edge_candidate hcore hM hSC s hs hτ hρ hne
    haτ hbτ hcτ haρ hbρ hcρ hxτ hxABC hyρ hyABC hxy hσ hxσ hyσ hnonself

#print axioms g2_reentry_sphere_cycle_candidate
#print axioms g2_reentry_potential_constant_star_candidate
#print axioms g2_no_nonself_complement_edge_candidate
#print axioms g2_no_witnessed_reentry_candidate
end Poincare
