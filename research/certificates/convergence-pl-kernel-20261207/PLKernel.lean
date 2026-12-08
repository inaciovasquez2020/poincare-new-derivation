import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

open scoped BigOperators
open scoped Sym2

namespace ConvergenceIntrinsicLink

open SimpleGraph

-- No ordering of graph vertices is assumed.
-- Deleting a bridge produces exactly two components.

theorem bridge_two_classes
    {V : Type*}
    (G : SimpleGraph V)
    (hc : G.Connected)
    {a b : V}
    (hb : G.IsBridge s(a,b)) :
    ∃ c d :
      (G.deleteEdges {s(a,b)}).ConnectedComponent,
      c ≠ d ∧ ∀ x, x = c ∨ x = d := by

  classical

  let H := G.deleteEdges {s(a,b)}

  have hn : ¬ H.Reachable a b :=
    (SimpleGraph.isBridge_iff.mp hb).2

  have step {u v : V}
      (huv : G.Adj u v)
      (hv : H.Reachable v a ∨ H.Reachable v b) :
      H.Reachable u a ∨ H.Reachable u b := by

    by_cases he : s(u,v) = s(a,b)

    · rcases Sym2.eq_iff.mp he with h | h

      · exact Or.inl
          (h.1.symm ▸
            (show H.Reachable a a from ⟨.nil⟩))

      · exact Or.inr
          (h.1.symm ▸
            (show H.Reachable b b from ⟨.nil⟩))

    · have hh : H.Adj u v :=
        SimpleGraph.deleteEdges_adj.mpr
          ⟨huv, by simpa using he⟩

      rcases hv with ha | hb'

      · exact Or.inl (hh.reachable.trans ha)

      · exact Or.inr (hh.reachable.trans hb')

  have propagate :
      ∀ {u v : V}, G.Walk u v →
        (H.Reachable v a ∨ H.Reachable v b) →
        (H.Reachable u a ∨ H.Reachable u b) := by

    intro u v p

    induction p with

    | nil =>
        exact id

    | cons h p ih =>
        intro hv
        exact step h (ih hv)

  refine ⟨H.connectedComponentMk a,
    H.connectedComponentMk b, ?_, ?_⟩

  · intro h
    exact hn (ConnectedComponent.exact h)

  · intro c

    refine ConnectedComponent.ind ?_ c

    intro v

    obtain ⟨p⟩ := hc.preconnected v a

    have h :=
      propagate p
        (Or.inl (show H.Reachable a a from ⟨.nil⟩))

    rcases h with ha | hb'

    · exact Or.inl (ConnectedComponent.sound ha)

    · exact Or.inr (ConnectedComponent.sound hb')

-- A boundary link has the tree edge count.
-- Its selected cutting adjacency must be a bridge.

theorem boundary_link_cut
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (hc : G.Connected)
    (hcount : Nat.card G.edgeSet + 1 = Nat.card V)
    {a b : V}
    (hab : G.Adj a b) :
    ∃ c d :
      (G.deleteEdges {s(a,b)}).ConnectedComponent,
      c ≠ d ∧ ∀ x, x = c ∨ x = d := by

  have ht : G.IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hc,hcount⟩

  have hb : G.IsBridge s(a,b) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
      ht.isAcyclic) hab

  exact bridge_two_classes G hc hb

-- Interior links are connected and 2-regular.
-- The first deletion produces a tree.
-- The second deletion gives exactly two classes.

theorem interior_link_cut
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (hc : G.Connected)
    (hd : ∀ v : V, (G.neighborSet v).ncard = 2)
    {a b x y : V}
    (hab : G.Adj a b)
    (hxy : G.Adj x y)
    (hne : s(x,y) ≠ s(a,b)) :
    ∃ c d :
      ((G.deleteEdges {s(a,b)}).deleteEdges
        {s(x,y)}).ConnectedComponent,
      c ≠ d ∧ ∀ z, z = c ∨ z = d := by

  classical

  letI : Fintype V := Fintype.ofFinite V

  have hcycles : G.IsCycles := by
    intro v _
    exact hd v

  let H := G.deleteEdges {s(a,b)}

  have hr : H.Reachable a b :=
    SimpleGraph.IsCycles.reachable_deleteEdges
      hab hcycles

  have hcH : H.Connected :=
    hc.connected_delete_edge_of_not_isBridge
      (fun hb => (SimpleGraph.isBridge_iff.mp hb).2 hr)

  have hdegree (v : V) : G.degree v = 2 := by
    rw [← SimpleGraph.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    exact hd v

  have hs := G.sum_degrees_eq_twice_card_edges

  have hsum :
      (∑ v : V, G.degree v) =
        Fintype.card V * 2 := by
    simp [hdegree]

  rw [hsum] at hs

  have heq : Nat.card G.edgeSet = Nat.card V := by
    rw [Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,
      SimpleGraph.card_edgeSet]
    omega

  have he : s(a,b) ∈ G.edgeSet := hab

  have hdel :
      Nat.card H.edgeSet + 1 =
        Nat.card G.edgeSet := by

    change
      Nat.card (G.deleteEdges {s(a,b)}).edgeSet + 1 =
        Nat.card G.edgeSet

    rw [SimpleGraph.edgeSet_deleteEdges,
      Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]

    exact Set.ncard_diff_singleton_add_one he

  have hcount :
      Nat.card H.edgeSet + 1 = Nat.card V :=
    hdel.trans heq

  have hxyH : H.Adj x y :=
    SimpleGraph.deleteEdges_adj.mpr
      ⟨hxy, by simpa using hne⟩

  exact boundary_link_cut H hcH hcount hxyH

end ConvergenceIntrinsicLink

#print axioms ConvergenceIntrinsicLink.bridge_two_classes
#print axioms ConvergenceIntrinsicLink.boundary_link_cut
#print axioms ConvergenceIntrinsicLink.interior_link_cut


namespace ConvergenceIncidence

open SimpleGraph
open scoped Sym2

noncomputable section

variable {V : Type*}

-- G is the ordinary simplicial link graph.
-- Its edges represent actual incident triangles.

def incidentTriangles (G : SimpleGraph V) (v : V) :
    Set G.edgeSet :=
  {e | v ∈ (e : Sym2 V)}

-- Distinct simplicial triangles cannot share
-- two radial edges.

theorem common_radial_unique
    (G : SimpleGraph V)
    (e f : G.edgeSet)
    (hne : e ≠ f)
    (u v : V)
    (heu : e ∈ incidentTriangles G u)
    (hfu : f ∈ incidentTriangles G u)
    (hev : e ∈ incidentTriangles G v)
    (hfv : f ∈ incidentTriangles G v) :
    u = v := by
  by_contra h
  apply hne
  apply Subtype.ext
  exact Sym2.eq_of_ne_mem h heu hev hfu hfv

-- Every radial edge of valence two determines
-- exactly one adjacency of incident triangles.
-- The correspondence is a marked bijection.

theorem radial_edge_bijection
    [Finite V]
    (G : SimpleGraph V)
    (hval : ∀ v : V,
      (incidentTriangles G v).ncard = 1 ∨
      (incidentTriangles G v).ncard = 2) :
    ∃ F :
      {v : V // (incidentTriangles G v).ncard = 2}
        ≃ G.lineGraph.edgeSet,
      ∀ v,
        incidentTriangles G v.val =
          ((F v).val : Set G.edgeSet) := by

  classical

  have exists_mark
      (v : {v : V //
        (incidentTriangles G v).ncard = 2}) :
      ∃ z : G.lineGraph.edgeSet,
        incidentTriangles G v.val =
          (z.val : Set G.edgeSet) := by

    obtain ⟨e,f,hne,hset⟩ :=
      Set.ncard_eq_two.mp v.property

    have he : e ∈ incidentTriangles G v.val := by
      rw [hset]
      simp

    have hf : f ∈ incidentTriangles G v.val := by
      rw [hset]
      simp

    have hadj : G.lineGraph.Adj e f :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hne,v.val,he,hf⟩

    refine ⟨⟨s(e,f),hadj⟩, ?_⟩
    simpa only [Sym2.coe_mk] using hset

  let F := fun v => Classical.choose (exists_mark v)

  have hF (v) :
      incidentTriangles G v.val =
        ((F v).val : Set G.edgeSet) :=
    Classical.choose_spec (exists_mark v)

  have hinj : Function.Injective F := by

    intro u v h
    apply Subtype.ext

    obtain ⟨e,f,hne,hu⟩ :=
      Set.ncard_eq_two.mp u.property

    have huv :
        incidentTriangles G u.val =
          incidentTriangles G v.val := by
      rw [hF u,hF v,h]

    have hv :
        incidentTriangles G v.val = {e,f} :=
      huv.symm.trans hu

    apply common_radial_unique G e f hne

    · rw [hu]; simp
    · rw [hu]; simp
    · rw [hv]; simp
    · rw [hv]; simp

  have hsurj : Function.Surjective F := by

    intro z

    obtain ⟨e,f,hz⟩ :
        ∃ e f : G.edgeSet, z.val = s(e,f) :=
      Sym2.inductionOn z.val
        (fun e f => ⟨e,f,rfl⟩)

    have hadj : G.lineGraph.Adj e f := by
      rw [← SimpleGraph.mem_edgeSet,← hz]
      exact z.property

    obtain ⟨hne,v,he,hf⟩ :=
      SimpleGraph.lineGraph_adj_iff_exists.mp hadj

    have hsub :
        ({e,f} : Set G.edgeSet) ⊆
          incidentTriangles G v := by

      intro x hx
      have hx' : x = e ∨ x = f := by
        simpa using hx

      rcases hx' with rfl | rfl
      · exact he
      · exact hf

    have hle :=
      Set.ncard_le_ncard hsub

    rw [Set.ncard_pair hne] at hle

    have htwo :
        (incidentTriangles G v).ncard = 2 := by
      rcases hval v with h | h
      · omega
      · exact h

    have hset :
        incidentTriangles G v = {e,f} := by

      symm
      apply Set.eq_of_subset_of_ncard_le hsub
      rw [htwo,Set.ncard_pair hne]

    let w :
        {v : V //
          (incidentTriangles G v).ncard = 2} :=
      ⟨v,htwo⟩

    refine ⟨w,Subtype.ext ?_⟩

    apply Sym2.ext
    intro x

    change
      x ∈ ((F w).val : Set G.edgeSet) ↔
        x ∈ (z.val : Set G.edgeSet)

    rw [← hF w]
    change x ∈ incidentTriangles G v ↔ _
    rw [hset,hz,Sym2.coe_mk]

  exact ⟨Equiv.ofBijective F ⟨hinj,hsurj⟩,hF⟩

-- Cut triangle adjacencies by removing their
-- shared radial edges.

def cutGraph
    (G : SimpleGraph V) (D : Set V) :
    SimpleGraph G.edgeSet where

  Adj e f :=
    e ≠ f ∧
      ∃ v, v ∉ D ∧
        e ∈ incidentTriangles G v ∧
        f ∈ incidentTriangles G v

  symm := by
    intro e f h
    obtain ⟨hne,v,hv,he,hf⟩ := h
    exact ⟨hne.symm,v,hv,hf,he⟩

  loopless := by
    constructor
    intro e h
    exact h.1 rfl

def deletedAdjacencies
    (G : SimpleGraph V) (D : Set V) :
    Set (Sym2 G.edgeSet) :=
  {z | ∃ v, v ∈ D ∧
    ∀ e, e ∈ z → e ∈ incidentTriangles G v}

-- The intrinsic cut graph is exactly the graph
-- obtained by deleting the marked adjacencies.

theorem cut_graph_exact
    (G : SimpleGraph V) (D : Set V) :
    cutGraph G D =
      G.lineGraph.deleteEdges
        (deletedAdjacencies G D) := by

  ext e f

  rw [SimpleGraph.deleteEdges_adj,
      SimpleGraph.lineGraph_adj_iff_exists]

  constructor

  · intro h
    obtain ⟨hne,v,hv,he,hf⟩ := h

    refine ⟨⟨hne,v,he,hf⟩,?_⟩

    intro hdel

    obtain ⟨w,hw,hs⟩ := hdel

    have hwe := hs e (Sym2.mem_mk_left e f)
    have hwf := hs f (Sym2.mem_mk_right e f)

    apply hv
    rw [common_radial_unique
      G e f hne v w he hf hwe hwf]
    exact hw

  · rintro ⟨⟨hne,v,he,hf⟩,hnot⟩

    refine ⟨hne,v,?_,he,hf⟩

    intro hv

    apply hnot

    refine ⟨v,hv,?_⟩

    intro x hx

    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact he
    · exact hf

-- At an interior vertex, every radial edge is
-- incident to exactly two triangles.
-- Derive the degree of the triangle graph.

theorem interior_lineGraph_degree
    (G : SimpleGraph V)
    (hval : ∀ v : V,
      (incidentTriangles G v).ncard = 2)
    (e : G.edgeSet) :
    (G.lineGraph.neighborSet e).ncard = 2 := by

  classical

  obtain ⟨a,b,hab'⟩ :
      ∃ a b : V, e.val = s(a,b) :=
    Sym2.inductionOn e.val
      (fun a b => ⟨a,b,rfl⟩)

  have hab : G.Adj a b := by
    rw [← SimpleGraph.mem_edgeSet,← hab']
    exact e.property

  have ha : e ∈ incidentTriangles G a := by
    change a ∈ e.val
    rw [hab']
    exact Sym2.mem_mk_left a b

  have hb : e ∈ incidentTriangles G b := by
    change b ∈ e.val
    rw [hab']
    exact Sym2.mem_mk_right a b

  have other
      (v : V)
      (he : e ∈ incidentTriangles G v) :
      ∃ f : G.edgeSet,
        e ≠ f ∧
        incidentTriangles G v = {e,f} := by

    obtain ⟨x,y,hne,hset⟩ :=
      Set.ncard_eq_two.mp (hval v)

    have he' : e = x ∨ e = y := by
      simpa [hset] using he

    rcases he' with rfl | rfl

    · exact ⟨y,hne,hset⟩

    · refine ⟨x,hne.symm,?_⟩
      rw [hset]
      ext z
      simp [or_comm]

  obtain ⟨f,hef,hA⟩ := other a ha
  obtain ⟨g,heg,hB⟩ := other b hb

  have hfa : f ∈ incidentTriangles G a := by
    rw [hA]; simp

  have hgb : g ∈ incidentTriangles G b := by
    rw [hB]; simp

  have hfg : f ≠ g := by

    intro h

    have hfb : f ∈ incidentTriangles G b := by
      rw [h]
      exact hgb

    apply hef
    apply Subtype.ext

    exact Sym2.eq_of_ne_mem hab.ne ha hb hfa hfb

  have hN :
      G.lineGraph.neighborSet e = {f,g} := by

    ext x

    change G.lineGraph.Adj e x ↔ _

    rw [SimpleGraph.lineGraph_adj_iff_exists]

    constructor

    · rintro ⟨hex,v,hev,hxv⟩

      rw [hab'] at hev

      rcases Sym2.mem_iff.mp hev with h | h

      · subst v

        have hx : x ∈ incidentTriangles G a :=
          hxv

        rw [hA] at hx

        have hx' : x = e ∨ x = f := by
          simpa using hx

        rcases hx' with h | h

        · exact False.elim (hex h.symm)

        · simp [h]

      · subst v

        have hx : x ∈ incidentTriangles G b :=
          hxv

        rw [hB] at hx

        have hx' : x = e ∨ x = g := by
          simpa using hx

        rcases hx' with h | h

        · exact False.elim (hex h.symm)

        · simp [h]

    · intro hx

      have hx' : x = f ∨ x = g := by
        simpa using hx

      rcases hx' with rfl | rfl

      · exact ⟨hef,a,ha,hfa⟩

      · exact ⟨heg,b,hb,hgb⟩

  rw [hN]
  exact Set.ncard_pair hfg

-- Ordinary boundary-link path counts transfer
-- to the triangle adjacency graph.

theorem boundary_lineGraph_count
    [Finite V]
    (G : SimpleGraph V)
    (hval : ∀ v : V,
      (incidentTriangles G v).ncard = 1 ∨
      (incidentTriangles G v).ncard = 2)
    (hboundary :
      ({v : V | (incidentTriangles G v).ncard = 2}
        : Set V).ncard + 2 = Nat.card V)
    (hpath : Nat.card G.edgeSet + 1 = Nat.card V) :
    Nat.card G.lineGraph.edgeSet + 1 =
      Nat.card G.edgeSet := by

  obtain ⟨F,_⟩ := radial_edge_bijection G hval

  have hc := Nat.card_congr F

  change
    ({v : V | (incidentTriangles G v).ncard = 2}
      : Set V).ncard =
        Nat.card G.lineGraph.edgeSet at hc

  omega

end

end ConvergenceIncidence

#print axioms ConvergenceIncidence.incidentTriangles

#print axioms ConvergenceIncidence.common_radial_unique

#print axioms ConvergenceIncidence.radial_edge_bijection

#print axioms ConvergenceIncidence.cutGraph

#print axioms ConvergenceIncidence.deletedAdjacencies

#print axioms ConvergenceIncidence.cut_graph_exact

#print axioms ConvergenceIncidence.interior_lineGraph_degree

#print axioms ConvergenceIncidence.boundary_lineGraph_count


namespace ConvergenceGlobalCut

open SimpleGraph
open scoped Sym2 BigOperators

noncomputable section

variable {V : Type*}

abbrev Face (K : Set (Finset V)) := ↥K

abbrev Corner (K : Set (Finset V)) (v : V) :=
  {t : Face K // v ∈ t.val}

-- Actual adjacency of triangles through a radial edge.

def cornerGraph
    (K : Set (Finset V)) (v : V) :
    SimpleGraph (Corner K v) where

  Adj t u :=
    t ≠ u ∧
      ∃ w : V, w ≠ v ∧
        w ∈ t.val.val ∧ w ∈ u.val.val

  symm := by
    intro t u h
    obtain ⟨hne,w,hw,ht,hu⟩ := h
    exact ⟨hne.symm,w,hw,hu,ht⟩

  loopless := by
    constructor
    intro t h
    exact h.1 rfl

-- Actual adjacencies marked by global cutting edges.

def markedAdj
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (v : V) :
    Set (Sym2 (Corner K v)) :=
  {p | p ∈ (cornerGraph K v).edgeSet ∧
    ∃ w : V, w ≠ v ∧ s(v,w) ∈ C ∧
      ∀ t, t ∈ p → w ∈ t.val.val}

def cutGraph
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (v : V) :
    SimpleGraph (Corner K v) :=
  (cornerGraph K v).deleteEdges (markedAdj K C v)

abbrev CutVertices
    (K : Set (Finset V))
    (C : Set (Sym2 V)) :=
  Σ v : V, (cutGraph K C v).ConnectedComponent

def cutVertexSet (C : Set (Sym2 V)) : Set V :=
  {v | ∃ e ∈ C, v ∈ e}

def cutVertexOf
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (t : Face K) (v : V)
    (hv : v ∈ t.val) :
    CutVertices K C :=
  ⟨v,(cutGraph K C v).connectedComponentMk ⟨t,hv⟩⟩

-- Two distinct actual triangles cannot share
-- two different radial edges at the same vertex.

theorem shared_radial_unique
    [DecidableEq V]
    (K : Set (Finset V))
    (h3 : ∀ t : Face K, t.val.card = 3)
    (v : V)
    (t u : Corner K v)
    (hne : t ≠ u)
    (a b : V)
    (ha : a ≠ v)
    (hb : b ≠ v)
    (hta : a ∈ t.val.val)
    (htb : b ∈ t.val.val)
    (hua : a ∈ u.val.val)
    (hub : b ∈ u.val.val) :
    a = b := by

  by_contra hab

  have hcard :
      ({v,a,b} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr
      ⟨v,a,b,ha.symm,hb.symm,hab,rfl⟩

  have exactTriangle
      (z : Corner K v)
      (hza : a ∈ z.val.val)
      (hzb : b ∈ z.val.val) :
      ({v,a,b} : Finset V) = z.val.val := by

    apply Finset.eq_of_subset_of_card_le

    · intro x hx
      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hx

      rcases hx with rfl | rfl | rfl
      · exact z.property
      · exact hza
      · exact hzb

    · rw [h3 z.val,hcard]

  apply hne
  apply Subtype.ext
  apply Subtype.ext

  exact (exactTriangle t hta htb).symm.trans
    (exactTriangle u hua hub)

-- The cut adjacency is precisely a shared
-- radial edge that was not marked for cutting.

theorem cut_graph_adj
    [DecidableEq V]
    (K : Set (Finset V))
    (h3 : ∀ t : Face K, t.val.card = 3)
    (C : Set (Sym2 V))
    (v : V)
    (t u : Corner K v) :
    (cutGraph K C v).Adj t u ↔
      t ≠ u ∧
        ∃ w : V, w ≠ v ∧
          s(v,w) ∉ C ∧
          w ∈ t.val.val ∧ w ∈ u.val.val := by

  rw [cutGraph,SimpleGraph.deleteEdges_adj]

  constructor

  · rintro ⟨⟨hne,w,hw,ht,hu⟩,hnot⟩

    refine ⟨hne,w,hw,?_,ht,hu⟩
    intro hm
    apply hnot

    refine ⟨⟨hne,w,hw,ht,hu⟩,w,hw,hm,?_⟩

    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ht
    · exact hu

  · rintro ⟨hne,w,hw,hn,ht,hu⟩

    refine ⟨⟨hne,w,hw,ht,hu⟩,?_⟩

    rintro ⟨_,a,ha,ham,hall⟩

    have hta := hall t (Sym2.mem_mk_left t u)
    have hua := hall u (Sym2.mem_mk_right t u)

    have hwa :=
      shared_radial_unique K h3 v t u hne
        w a hw ha ht hta hu hua

    exact hn (hwa.symm ▸ ham)

-- Actual uncut edges retain their original
-- identification between incident triangles.

theorem uncut_corner_identification
    [DecidableEq V]
    (K : Set (Finset V))
    (h3 : ∀ t : Face K, t.val.card = 3)
    (C : Set (Sym2 V))
    (t u : Face K)
    (v w : V)
    (htv : v ∈ t.val)
    (huv : v ∈ u.val)
    (htw : w ∈ t.val)
    (huw : w ∈ u.val)
    (hw : w ≠ v)
    (hn : s(v,w) ∉ C) :
    cutVertexOf K C t v htv =
      cutVertexOf K C u v huv := by

  by_cases h : t = u

  · subst u
    rfl

  · let x : Corner K v := ⟨t,htv⟩
    let y : Corner K v := ⟨u,huv⟩

    have hxy : x ≠ y := by
      intro he
      exact h (congrArg Subtype.val he)

    have hadj : (cutGraph K C v).Adj x y :=
      (cut_graph_adj K h3 C v x y).mpr
        ⟨hxy,w,hw,hn,htw,huw⟩

    have hc :=
      ConnectedComponent.sound hadj.reachable

    exact congrArg
      (fun z => (⟨v,z⟩ : CutVertices K C)) hc

-- Original global edges are extracted from
-- the actual triangle set.

def edgeSet (K : Set (Finset V)) :
    Set (Sym2 V) :=
  {e | ∃ (t : Face K) (a b : V),
    a ≠ b ∧ e = s(a,b) ∧
    a ∈ t.val ∧ b ∈ t.val}

abbrev Edge (K : Set (Finset V)) :=
  ↥(edgeSet K)

def edgeFaces
    (K : Set (Finset V))
    (e : Edge K) :
    Set (Face K) :=
  {t | ∀ x, x ∈ e.val → x ∈ t.val}

-- An uncut edge has one copy.
-- A cut edge has one copy for each incident face.

def edgeFiber
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (e : Edge K) : Type _ := by

  classical
  exact if e.val ∈ C then ↥(edgeFaces K e) else PUnit

instance edgeFiberFinite
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (e : Edge K) :
    Finite (edgeFiber K C e) := by

  classical
  unfold edgeFiber
  split <;> infer_instance

abbrev CutEdges
    (K : Set (Finset V))
    (C : Set (Sym2 V)) :=
  Σ e : Edge K, edgeFiber K C e

-- A finite type with exactly two distinct
-- representatives has cardinality two.

theorem two_count_of_cover
    {X : Type*} [Finite X]
    {c d : X}
    (hne : c ≠ d)
    (hcover : ∀ x : X, x = c ∨ x = d) :
    Nat.card X = 2 := by

  classical

  let f : Bool → X :=
    fun b => if b then c else d

  have hi : Function.Injective f := by
    intro p q hp
    cases p <;> cases q <;> simp_all [f,eq_comm]

  have hs : Function.Surjective f := by
    intro x

    rcases hcover x with rfl | rfl

    · exact ⟨true,by simp [f]⟩
    · exact ⟨false,by simp [f]⟩

  calc
    Nat.card X = Nat.card Bool :=
      Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm
    _ = 2 := by simp [Nat.card_eq_fintype_card]

theorem connected_count
    {X : Type*} [Finite X]
    (G : SimpleGraph X)
    (hc : G.Connected) :
    Nat.card G.ConnectedComponent = 1 := by

  obtain ⟨v⟩ := hc.nonempty

  let f : Unit → G.ConnectedComponent :=
    fun _ => G.connectedComponentMk v

  have hi : Function.Injective f := by
    intro a b _
    exact Subsingleton.elim a b

  have hs : Function.Surjective f := by

    intro q
    refine ConnectedComponent.ind ?_ q
    intro w

    exact ⟨(),ConnectedComponent.sound
      (hc.preconnected v w)⟩

  calc
    Nat.card G.ConnectedComponent = Nat.card Unit :=
      Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm
    _ = 1 := by simp [Nat.card_eq_fintype_card]

-- The exact local manifold-cut alternatives.
-- No component cardinality is assumed.

def LocalCutCase
    {X : Type*}
    (G : SimpleGraph X)
    (M : Set (Sym2 X)) : Prop :=

  (∃ a b : X,
    G.Adj a b ∧
    Nat.card G.edgeSet + 1 = Nat.card X ∧
    M = {s(a,b)}) ∨

  (∃ a b x y : X,
    G.Adj a b ∧ G.Adj x y ∧
    s(x,y) ≠ s(a,b) ∧
    (∀ z : X, (G.neighborSet z).ncard = 2) ∧
    M = ({s(a,b)} : Set (Sym2 X)) ∪ {s(x,y)})

-- Apply the verified graph-cut classification
-- to each actual vertex of the global triangle set.

open scoped Classical
theorem global_vertex_fiber
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v))
    (v : V) :
    Nat.card (cutGraph K C v).ConnectedComponent =
      (if v ∈ cutVertexSet C then 2 else 1) := by

  classical

  change
    Nat.card ((cornerGraph K v).deleteEdges
      (markedAdj K C v)).ConnectedComponent =
        (if v ∈ cutVertexSet C then 2 else 1)

  by_cases hv : v ∈ cutVertexSet C

  · rw [if_pos hv]

    rcases hcase v hv with h | h

    · obtain ⟨a,b,hab,hcount,hm⟩ := h
      rw [hm]

      obtain ⟨c,d,hne,hcover⟩ :=
        ConvergenceIntrinsicLink.boundary_link_cut
          (cornerGraph K v) (hc v) hcount hab

      exact two_count_of_cover hne hcover

    · obtain ⟨a,b,x,y,hab,hxy,hne,hd,hm⟩ := h

      rw [hm,← SimpleGraph.deleteEdges_deleteEdges]

      obtain ⟨c,d,hcd,hcover⟩ :=
        ConvergenceIntrinsicLink.interior_link_cut
          (cornerGraph K v) (hc v) hd hab hxy hne

      exact two_count_of_cover hcd hcover

  · rw [if_neg hv]

    have hm : markedAdj K C v = ∅ := by

      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz

      obtain ⟨_,w,_,hw,_⟩ := hz

      exact hv ⟨s(v,w),hw,Sym2.mem_mk_left v w⟩

    rw [hm,SimpleGraph.deleteEdges_empty]

    exact connected_count (cornerGraph K v) (hc v)

-- Global dependent-sum enumeration.

theorem sigma_marked_count
    {A : Type*} [Fintype A]
    (B : A → Type*)
    [∀ a, Finite (B a)]
    (P : A → Prop)
    (h : ∀ a,
      Nat.card (B a) = (if P a then 2 else 1)) :
    Nat.card (Sigma B) =
      Nat.card A + Nat.card {a : A // P a} := by

  classical

  letI : ∀ a : A, Fintype (B a) :=
    fun a => Fintype.ofFinite (B a)

  letI : Fintype {a : A // P a} :=
    Fintype.ofFinite _

  have h' (a : A) :
      Nat.card (B a) =
        1 + (if P a then 1 else 0) := by
    rw [h a]
    by_cases hp : P a <;> simp [hp]

  calc

    Nat.card (Sigma B) =
        ∑ a : A, Nat.card (B a) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

    _ = ∑ a : A, (1 + if P a then 1 else 0) :=
      Finset.sum_congr rfl (fun a _ => h' a)

    _ = Nat.card A + Nat.card {a : A // P a} := by
      rw [Finset.sum_add_distrib]
      simp [Nat.card_eq_fintype_card,
        Fintype.card_subtype,Finset.sum_ite]

theorem global_vertex_count
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v)) :
    Nat.card (CutVertices K C) =
      Nat.card V + Nat.card ↥(cutVertexSet C) := by

  classical

  exact sigma_marked_count
    (fun v : V => (cutGraph K C v).ConnectedComponent)
    (fun v => v ∈ cutVertexSet C)
    (global_vertex_fiber K C hc hcase)

theorem global_edge_count
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (hcut : ∀ e : Edge K, e.val ∈ C →
      Nat.card ↥(edgeFaces K e) = 2) :
    Nat.card (CutEdges K C) =
      Nat.card (Edge K) +
        Nat.card {e : Edge K // e.val ∈ C} := by

  classical

  letI : Fintype (Edge K) := Fintype.ofFinite _

  apply sigma_marked_count

  intro e

  by_cases he : e.val ∈ C

  · simp only [edgeFiber,he,if_true]
    exact hcut e he

  · simp [edgeFiber,he,Nat.card_eq_fintype_card]

-- Main global counting theorem.
-- Faces are the original triangles.

theorem global_cut_euler
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v))
    (hcut : ∀ e : Edge K, e.val ∈ C →
      Nat.card ↥(edgeFaces K e) = 2) :
    ((Nat.card (CutVertices K C) : ℤ) -
      Nat.card (CutEdges K C) + Nat.card (Face K)) -
    ((Nat.card V : ℤ) -
      Nat.card (Edge K) + Nat.card (Face K)) =
    (Nat.card ↥(cutVertexSet C) : ℤ) -
      Nat.card {e : Edge K // e.val ∈ C} := by

  have hv := global_vertex_count K C hc hcase
  have he := global_edge_count K C hcut

  omega

-- Arc-count transfer once the actual disjoint
-- simplicial paths have been enumerated.

theorem global_cut_euler_arcs
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v))
    (hcut : ∀ e : Edge K, e.val ∈ C →
      Nat.card ↥(edgeFaces K e) = 2)
    (g : ℕ)
    (harcs : Nat.card ↥(cutVertexSet C) =
      Nat.card {e : Edge K // e.val ∈ C} + g) :
    (Nat.card (CutVertices K C) : ℤ) -
      Nat.card (CutEdges K C) + Nat.card (Face K) =
    (Nat.card V : ℤ) -
      Nat.card (Edge K) + Nat.card (Face K) + g := by

  have h := global_cut_euler K C hc hcase hcut
  omega

end

end ConvergenceGlobalCut

#print axioms ConvergenceGlobalCut.Face

#print axioms ConvergenceGlobalCut.Corner

#print axioms ConvergenceGlobalCut.cornerGraph

#print axioms ConvergenceGlobalCut.markedAdj

#print axioms ConvergenceGlobalCut.cutGraph

#print axioms ConvergenceGlobalCut.CutVertices

#print axioms ConvergenceGlobalCut.cutVertexSet

#print axioms ConvergenceGlobalCut.cutVertexOf

#print axioms ConvergenceGlobalCut.shared_radial_unique

#print axioms ConvergenceGlobalCut.cut_graph_adj

#print axioms ConvergenceGlobalCut.uncut_corner_identification

#print axioms ConvergenceGlobalCut.edgeSet

#print axioms ConvergenceGlobalCut.Edge

#print axioms ConvergenceGlobalCut.edgeFaces

#print axioms ConvergenceGlobalCut.edgeFiber

#print axioms ConvergenceGlobalCut.edgeFiberFinite

#print axioms ConvergenceGlobalCut.CutEdges

#print axioms ConvergenceGlobalCut.two_count_of_cover

#print axioms ConvergenceGlobalCut.connected_count

#print axioms ConvergenceGlobalCut.LocalCutCase

#print axioms ConvergenceGlobalCut.global_vertex_fiber

#print axioms ConvergenceGlobalCut.sigma_marked_count

#print axioms ConvergenceGlobalCut.global_vertex_count

#print axioms ConvergenceGlobalCut.global_edge_count

#print axioms ConvergenceGlobalCut.global_cut_euler

#print axioms ConvergenceGlobalCut.global_cut_euler_arcs


namespace ConvergenceRealization

open SimpleGraph ConvergenceGlobalCut
open scoped Classical Sym2 BigOperators

noncomputable section

variable {V : Type*}

-- Deleting any edge of a connected finite
-- 2-regular graph produces a tree.

theorem cycle_delete_tree
    {X : Type*} [Finite X]
    (G : SimpleGraph X)
    (hc : G.Connected)
    (hd : ∀ v : X, (G.neighborSet v).ncard = 2)
    {a b : X}
    (hab : G.Adj a b) :
    (G.deleteEdges {s(a,b)}).IsTree := by

  classical

  letI : Fintype X := Fintype.ofFinite X

  have hcycles : G.IsCycles := by
    intro v _
    exact hd v

  let H := G.deleteEdges {s(a,b)}

  have hr : H.Reachable a b :=
    SimpleGraph.IsCycles.reachable_deleteEdges
      hab hcycles

  have hcH : H.Connected :=
    hc.connected_delete_edge_of_not_isBridge
      (fun hb => (SimpleGraph.isBridge_iff.mp hb).2 hr)

  have hdegree (v : X) : G.degree v = 2 := by
    rw [← SimpleGraph.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    exact hd v

  have hs := G.sum_degrees_eq_twice_card_edges

  have hsum :
      (∑ v : X, G.degree v) =
        Fintype.card X * 2 := by
    simp [hdegree]

  rw [hsum] at hs

  have heq : Nat.card G.edgeSet = Nat.card X := by
    rw [Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,
      SimpleGraph.card_edgeSet]
    omega

  have he : s(a,b) ∈ G.edgeSet := hab

  have hdel :
      Nat.card H.edgeSet + 1 =
        Nat.card G.edgeSet := by

    change
      Nat.card (G.deleteEdges {s(a,b)}).edgeSet + 1 =
        Nat.card G.edgeSet

    rw [SimpleGraph.edgeSet_deleteEdges,
      Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]

    exact Set.ncard_diff_singleton_add_one he

  exact SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨hcH,hdel.trans heq⟩

-- Every marked adjacency has its endpoints
-- separated by the complete local cut.

theorem marked_separated
    {X : Type*} [Finite X]
    (G : SimpleGraph X)
    (M : Set (Sym2 X))
    (hc : G.Connected)
    (hcase : LocalCutCase G M)
    {p q : X}
    (hm : s(p,q) ∈ M) :
    ¬ (G.deleteEdges M).Reachable p q := by

  classical

  rcases hcase with h | h

  · obtain ⟨a,b,hab,hcount,hM⟩ := h

    have ht : G.IsTree :=
      SimpleGraph.isTree_iff_connected_and_card.mpr
        ⟨hc,hcount⟩

    have hb : G.IsBridge s(a,b) :=
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
        ht.isAcyclic) hab

    have he : s(p,q) = s(a,b) := by
      simpa [hM] using hm

    have hb' : G.IsBridge s(p,q) := by
      rw [he]
      exact hb

    rw [hM,← he]

    exact (SimpleGraph.isBridge_iff.mp hb').2

  · obtain ⟨a,b,x,y,hab,hxy,hne,hd,hM⟩ := h

    have he :
        s(p,q) = s(a,b) ∨ s(p,q) = s(x,y) := by
      simpa only [hM, Set.mem_union, Set.mem_singleton_iff] using hm

    rcases he with he | he

    · let H := G.deleteEdges {s(x,y)}

      have ht : H.IsTree :=
        cycle_delete_tree G hc hd hxy

      have haH : H.Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr
          ⟨hab,by simpa using Ne.symm hne⟩

      have hb : H.IsBridge s(a,b) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
          ht.isAcyclic) haH

      have hb' : H.IsBridge s(p,q) := by
        rw [he]
        exact hb

      have hG :
          G.deleteEdges M =
            H.deleteEdges {s(p,q)} := by
        dsimp [H]
        rw [SimpleGraph.deleteEdges_deleteEdges,hM,he,
          Set.union_comm]

      rw [hG]

      exact (SimpleGraph.isBridge_iff.mp hb').2

    · let H := G.deleteEdges {s(a,b)}

      have ht : H.IsTree :=
        cycle_delete_tree G hc hd hab

      have hxH : H.Adj x y :=
        SimpleGraph.deleteEdges_adj.mpr
          ⟨hxy,by simpa using hne⟩

      have hb : H.IsBridge s(x,y) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
          ht.isAcyclic) hxH

      have hb' : H.IsBridge s(p,q) := by
        rw [he]
        exact hb

      have hG :
          G.deleteEdges M =
            H.deleteEdges {s(p,q)} := by
        dsimp [H]
        rw [SimpleGraph.deleteEdges_deleteEdges,hM,he]

      rw [hG]

      exact (SimpleGraph.isBridge_iff.mp hb').2

-- Distinct incident triangles are separated
-- at an endpoint of a marked original edge.

theorem marked_corner_separated
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v))
    (t u : Face K)
    (htu : t ≠ u)
    (v w : V)
    (htv : v ∈ t.val)
    (huv : v ∈ u.val)
    (htw : w ∈ t.val)
    (huw : w ∈ u.val)
    (hw : w ≠ v)
    (hm : s(v,w) ∈ C) :
    cutVertexOf K C t v htv ≠
      cutVertexOf K C u v huv := by

  classical

  let x : Corner K v := ⟨t,htv⟩
  let y : Corner K v := ⟨u,huv⟩

  have hxy : x ≠ y := by
    intro h
    exact htu (congrArg Subtype.val h)

  have hv : v ∈ cutVertexSet C :=
    ⟨s(v,w),hm,Sym2.mem_mk_left v w⟩

  have hmarked : s(x,y) ∈ markedAdj K C v := by

    refine ⟨?_,w,hw,hm,?_⟩

    · exact ⟨hxy,w,hw,htw,huw⟩

    · intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact htw
      · exact huw

  have hn :
      ¬ (cutGraph K C v).Reachable x y :=
    marked_separated
      (cornerGraph K v)
      (markedAdj K C v)
      (hc v) (hcase v hv) hmarked

  intro he

  have hq :
      (cutGraph K C v).connectedComponentMk x =
      (cutGraph K C v).connectedComponentMk y :=
    sigma_mk_injective
      (β := fun w : V =>
        (cutGraph K C w).ConnectedComponent)
      (i := v) he

  exact hn (ConnectedComponent.exact hq)

-- Actual lifted triangles as finite vertex sets.

def liftedTriangle
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (t : Face K) :
    Finset (CutVertices K C) :=
  t.val.attach.image
    (fun v => cutVertexOf K C t v.val v.property)

def liftedTriangles
    (K : Set (Finset V))
    (C : Set (Sym2 V)) :
    Set (Finset (CutVertices K C)) :=
  Set.range (liftedTriangle K C)

theorem lifted_triangle_projection
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (t : Face K) :
    (liftedTriangle K C t).image
      (fun v => v.1) = t.val := by

  unfold liftedTriangle
  rw [Finset.image_image]
  exact Finset.attach_image_val

theorem lifted_triangle_injective
    (K : Set (Finset V))
    (C : Set (Sym2 V)) :
    Function.Injective (liftedTriangle K C) := by

  intro t u h

  have he := congrArg
    (fun s : Finset (CutVertices K C) =>
      s.image (fun v => v.1)) h

  change
    (liftedTriangle K C t).image (fun v => v.1) =
    (liftedTriangle K C u).image (fun v => v.1) at he

  rw [lifted_triangle_projection,
      lifted_triangle_projection] at he

  exact Subtype.ext he

theorem lifted_triangle_card
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (t : Face K) :
    (liftedTriangle K C t).card = t.val.card := by

  unfold liftedTriangle

  have hi : Function.Injective
      (fun v : ↥t.val =>
        cutVertexOf K C t v.val v.property) := by

    intro a b h

    exact Subtype.ext
      (congrArg (fun z : CutVertices K C => z.1) h)

  rw [Finset.card_image_of_injective _ hi,
    Finset.card_attach]

-- No unused vertices are introduced.

theorem every_cut_vertex_used
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (z : CutVertices K C) :
    ∃ t : Face K, z ∈ liftedTriangle K C t := by

  obtain ⟨v,c⟩ := z

  refine ConnectedComponent.ind ?_ c

  intro t

  refine ⟨t.val,?_⟩

  unfold liftedTriangle

  exact Finset.mem_image.mpr
    ⟨⟨v,t.property⟩,Finset.mem_attach _ _,rfl⟩

-- Choose an orientation of each original
-- unordered edge solely for its representation.

theorem edgeEnds_exists
    (K : Set (Finset V))
    (e : Edge K) :
    ∃ p : V × V,
      p.1 ≠ p.2 ∧ e.val = s(p.1,p.2) := by

  obtain ⟨t,a,b,hab,he,ha,hb⟩ := e.property
  exact ⟨(a,b),hab,he⟩

def edgeEnds
    (K : Set (Finset V))
    (e : Edge K) : V × V :=
  Classical.choose (edgeEnds_exists K e)

theorem edgeEnds_spec
    (K : Set (Finset V))
    (e : Edge K) :
    (edgeEnds K e).1 ≠ (edgeEnds K e).2 ∧
      e.val = s((edgeEnds K e).1,(edgeEnds K e).2) :=
  Classical.choose_spec (edgeEnds_exists K e)

theorem ends_mem
    (K : Set (Finset V))
    (e : Edge K)
    (t : ↥(edgeFaces K e)) :
    (edgeEnds K e).1 ∈ t.val.val ∧
      (edgeEnds K e).2 ∈ t.val.val := by

  constructor

  · apply t.property
    rw [(edgeEnds_spec K e).2]
    exact Sym2.mem_mk_left _ _

  · apply t.property
    rw [(edgeEnds_spec K e).2]
    exact Sym2.mem_mk_right _ _

def liftedEdge
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (e : Edge K)
    (t : ↥(edgeFaces K e)) :
    Sym2 (CutVertices K C) :=
  s(
    cutVertexOf K C t.val
      (edgeEnds K e).1 (ends_mem K e t).1,
    cutVertexOf K C t.val
      (edgeEnds K e).2 (ends_mem K e t).2
  )

-- Independence of the chosen edge orientation.

theorem liftedEdge_eq_pair
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (e : Edge K)
    (t : ↥(edgeFaces K e))
    (a b : V)
    (he : e.val = s(a,b))
    (ha : a ∈ t.val.val)
    (hb : b ∈ t.val.val) :
    liftedEdge K C e t =
      s(cutVertexOf K C t.val a ha,
        cutVertexOf K C t.val b hb) := by

  have h :=
    Sym2.eq_iff.mp
      ((edgeEnds_spec K e).2.symm.trans he)

  unfold liftedEdge

  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩

  · subst a
    subst b
    rfl

  · subst a
    subst b
    exact Sym2.eq_swap

theorem liftedEdge_project
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (e : Edge K)
    (t : ↥(edgeFaces K e)) :
    (liftedEdge K C e t).map
      (fun v : CutVertices K C => v.1) = e.val := by

  unfold liftedEdge
  rw [Sym2.map_mk]

  exact (edgeEnds_spec K e).2.symm

-- Exact kernel of the realized edge map.

theorem liftedEdge_eq_iff
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (h3 : ∀ t : Face K, t.val.card = 3)
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v))
    (e : Edge K)
    (t u : ↥(edgeFaces K e)) :
    liftedEdge K C e t = liftedEdge K C e u ↔
      e.val ∉ C ∨ t = u := by

  classical

  let a := (edgeEnds K e).1
  let b := (edgeEnds K e).2

  have hab : a ≠ b := (edgeEnds_spec K e).1
  have he : e.val = s(a,b) := (edgeEnds_spec K e).2

  have hta : a ∈ t.val.val := (ends_mem K e t).1
  have htb : b ∈ t.val.val := (ends_mem K e t).2

  have hua : a ∈ u.val.val := (ends_mem K e u).1
  have hub : b ∈ u.val.val := (ends_mem K e u).2

  constructor

  · intro h

    by_cases hm : e.val ∈ C

    · right

      by_contra hne

      have htu : t.val ≠ u.val :=
        fun h' => hne (Subtype.ext h')

      rw [liftedEdge_eq_pair K C e t a b he hta htb,
          liftedEdge_eq_pair K C e u a b he hua hub] at h

      have hmark : s(a,b) ∈ C := he ▸ hm

      rcases Sym2.eq_iff.mp h with h | h

      · exact
          marked_corner_separated K C hc hcase
            t.val u.val htu a b hta hua htb hub
            hab.symm hmark h.1

      · exact hab
          (congrArg (fun z : CutVertices K C => z.1) h.1)

    · exact Or.inl hm

  · rintro (hm | rfl)

    · have hmab : s(a,b) ∉ C := he ▸ hm

      have hmba : s(b,a) ∉ C := by
        rwa [Sym2.eq_swap]

      rw [liftedEdge_eq_pair K C e t a b he hta htb,
          liftedEdge_eq_pair K C e u a b he hua hub]

      rw [uncut_corner_identification K h3 C
          t.val u.val a b hta hua htb hub hab.symm hmab,
          uncut_corner_identification K h3 C
          t.val u.val b a htb hub hta hua hab hmba]

    · rfl

-- Each lifted edge is generated by an actual
-- lifted triangle.

theorem liftedEdge_mem
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (e : Edge K)
    (t : ↥(edgeFaces K e)) :
    liftedEdge K C e t ∈
      ConvergenceGlobalCut.edgeSet
        (liftedTriangles K C) := by

  let a := (edgeEnds K e).1
  let b := (edgeEnds K e).2

  let x := cutVertexOf K C t.val a
    (ends_mem K e t).1

  let y := cutVertexOf K C t.val b
    (ends_mem K e t).2

  have hxy : x ≠ y := by

    intro h

    exact (edgeEnds_spec K e).1
      (congrArg (fun z : CutVertices K C => z.1) h)

  let f : Face (liftedTriangles K C) :=
    ⟨liftedTriangle K C t.val,⟨t.val,rfl⟩⟩

  refine ⟨f,x,y,hxy,rfl,?_,?_⟩

  · exact Finset.mem_image.mpr
      ⟨⟨a,(ends_mem K e t).1⟩,
        Finset.mem_attach _ _,rfl⟩

  · exact Finset.mem_image.mpr
      ⟨⟨b,(ends_mem K e t).2⟩,
        Finset.mem_attach _ _,rfl⟩

-- The image over each original edge is exactly
-- the previously verified edge-copy fiber.

theorem edgeFiber_equiv_range
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (h3 : ∀ t : Face K, t.val.card = 3)
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v))
    (e : Edge K) :
    Nonempty
      (edgeFiber K C e ≃
        ↥(Set.range (liftedEdge K C e))) := by

  classical

  by_cases hm : e.val ∈ C

  · have hi : Function.Injective (liftedEdge K C e) := by

      intro t u h

      rcases
        (liftedEdge_eq_iff K C h3 hc hcase e t u).mp h
        with h' | h'

      · exact False.elim (h' hm)

      · exact h'

    unfold edgeFiber
    rw [if_pos hm]

    exact ⟨Equiv.ofInjective _ hi⟩

  · obtain ⟨t,a,b,hab,he,ha,hb⟩ := e.property

    have ht : t ∈ edgeFaces K e := by

      intro x hx
      rw [he] at hx

      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha
      · exact hb

    let u : ↥(edgeFaces K e) := ⟨t,ht⟩

    let f : PUnit → ↥(Set.range (liftedEdge K C e)) :=
      fun _ => ⟨liftedEdge K C e u,⟨u,rfl⟩⟩

    have hi : Function.Injective f := by
      intro x y _
      exact Subsingleton.elim x y

    have hs : Function.Surjective f := by

      intro z

      obtain ⟨w,hw⟩ := z.property

      refine ⟨PUnit.unit,Subtype.ext ?_⟩

      change liftedEdge K C e u = z.val

      exact
        ((liftedEdge_eq_iff K C h3 hc hcase e u w).mpr
          (Or.inl hm)).trans hw

    unfold edgeFiber
    rw [if_neg hm]

    exact ⟨Equiv.ofBijective f ⟨hi,hs⟩⟩

-- Main realization theorem: the actual edge
-- set has exactly the constructed edge copies.

theorem realized_edges_equiv
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (h3 : ∀ t : Face K, t.val.card = 3)
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v)) :
    Nonempty
      (CutEdges K C ≃ Edge (liftedTriangles K C)) := by

  classical

  let A :=
    Σ e : Edge K, ↥(Set.range (liftedEdge K C e))

  let F : A → Edge (liftedTriangles K C) :=
    fun p => ⟨p.2.val,by
      obtain ⟨t,ht⟩ := p.2.property
      rw [← ht]
      exact liftedEdge_mem K C p.1 t⟩

  have hproj (p : A) :
      (F p).val.map
        (fun z : CutVertices K C => z.1) = p.1.val := by

    obtain ⟨t,ht⟩ := p.2.property

    change p.2.val.map
      (fun z : CutVertices K C => z.1) = p.1.val

    rw [← ht]

    exact liftedEdge_project K C p.1 t

  have hi : Function.Injective F := by

    intro p q h

    have hpq : p.1 = q.1 := by

      apply Subtype.ext

      have hp := hproj p
      have hq := hproj q

      rw [h] at hp

      exact hp.symm.trans hq

    rcases p with ⟨e,x⟩
    rcases q with ⟨f,y⟩

    change e = f at hpq
    subst f

    have hv : x.val = y.val :=
      congrArg
        (fun z : Edge (liftedTriangles K C) => z.val) h

    have hxy : x = y := Subtype.ext hv

    subst y
    rfl

  have hs : Function.Surjective F := by

    intro z

    obtain ⟨t,x,y,hxy,hz,hxt,hyt⟩ := z.property

    obtain ⟨u,hu⟩ := t.property

    change liftedTriangle K C u = t.val at hu

    rw [← hu] at hxt hyt

    obtain ⟨a,_,ha⟩ :=
      Finset.mem_image.mp hxt

    obtain ⟨b,_,hb⟩ :=
      Finset.mem_image.mp hyt

    change
      cutVertexOf K C u a.val a.property = x at ha

    change
      cutVertexOf K C u b.val b.property = y at hb

    have hab : a.val ≠ b.val := by

      intro h

      have h' : a = b := Subtype.ext h

      subst b

      exact hxy (ha.symm.trans hb)

    let e : Edge K :=
      ⟨s(a.val,b.val),
        ⟨u,a.val,b.val,hab,rfl,a.property,b.property⟩⟩

    have hface : u ∈ edgeFaces K e := by

      intro v hv

      change v ∈ s(a.val,b.val) at hv

      rcases Sym2.mem_iff.mp hv with h | h

      · rw [h]
        exact a.property

      · rw [h]
        exact b.property

    let w : ↥(edgeFaces K e) := ⟨u,hface⟩

    have he : e.val = s(a.val,b.val) := rfl

    have hp : liftedEdge K C e w = z.val := by

      rw [liftedEdge_eq_pair K C e w
        a.val b.val he a.property b.property]

      rw [ha,hb,hz]

    refine ⟨⟨e,⟨liftedEdge K C e w,⟨w,rfl⟩⟩⟩,?_⟩

    exact Subtype.ext hp

  let E : CutEdges K C ≃ A :=
    Equiv.sigmaCongrRight
      (fun e => Classical.choice
        (edgeFiber_equiv_range K C h3 hc hcase e))

  exact ⟨E.trans (Equiv.ofBijective F ⟨hi,hs⟩)⟩

-- Euler count of the actual lifted triangles
-- and the edges generated by those triangles.

theorem realized_euler
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (h3 : ∀ t : Face K, t.val.card = 3)
    (hc : ∀ v : V, (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase (cornerGraph K v) (markedAdj K C v))
    (hcut : ∀ e : Edge K, e.val ∈ C →
      Nat.card ↥(edgeFaces K e) = 2) :
    ((Nat.card (CutVertices K C) : ℤ) -
      Nat.card (Edge (liftedTriangles K C)) +
      Nat.card (Face (liftedTriangles K C))) -
    ((Nat.card V : ℤ) -
      Nat.card (Edge K) + Nat.card (Face K)) =
    (Nat.card ↥(cutVertexSet C) : ℤ) -
      Nat.card {e : Edge K // e.val ∈ C} := by

  obtain ⟨E⟩ := realized_edges_equiv K C h3 hc hcase

  have he := Nat.card_congr E

  have hf :
      Nat.card (Face K) =
        Nat.card (Face (liftedTriangles K C)) :=
    Nat.card_congr
      (Equiv.ofInjective
        (liftedTriangle K C)
        (lifted_triangle_injective K C))

  have h := global_cut_euler K C hc hcase hcut

  omega

end

end ConvergenceRealization

#print axioms ConvergenceRealization.cycle_delete_tree

#print axioms ConvergenceRealization.marked_separated

#print axioms ConvergenceRealization.marked_corner_separated

#print axioms ConvergenceRealization.liftedTriangle

#print axioms ConvergenceRealization.liftedTriangles

#print axioms ConvergenceRealization.lifted_triangle_projection

#print axioms ConvergenceRealization.lifted_triangle_injective

#print axioms ConvergenceRealization.lifted_triangle_card

#print axioms ConvergenceRealization.every_cut_vertex_used

#print axioms ConvergenceRealization.edgeEnds_exists

#print axioms ConvergenceRealization.edgeEnds

#print axioms ConvergenceRealization.edgeEnds_spec

#print axioms ConvergenceRealization.ends_mem

#print axioms ConvergenceRealization.liftedEdge

#print axioms ConvergenceRealization.liftedEdge_eq_pair

#print axioms ConvergenceRealization.liftedEdge_project

#print axioms ConvergenceRealization.liftedEdge_eq_iff

#print axioms ConvergenceRealization.liftedEdge_mem

#print axioms ConvergenceRealization.edgeFiber_equiv_range

#print axioms ConvergenceRealization.realized_edges_equiv

#print axioms ConvergenceRealization.realized_euler


namespace ConvergencePLKernel

open SimpleGraph
open ConvergenceGlobalCut
open ConvergenceRealization

open scoped Classical Sym2

noncomputable section

variable {V : Type*}

-- A triangle containing the complete nonzero
-- support of a barycentric point.

abbrev SupportedFace
    (K : Set (Finset V))
    (S : Set V) :=
  {t : Face K // ∀ v ∈ S, v ∈ t.val}

-- The lifted corner corresponding to every
-- vertex of the barycentric support.

def supportLift
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (S : Set V)
    (t : SupportedFace K S) :
    ↥S → CutVertices K C :=
  fun v =>
    cutVertexOf K C t.val v.val
      (t.property v.val v.property)

-- Elementary geometric gluing:
-- the entire support lies in a shared uncut edge.

def glueStep
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (S : Set V)
    (t u : SupportedFace K S) : Prop :=
  ∃ a b : V,
    a ≠ b ∧
    s(a,b) ∉ C ∧
    (∀ v ∈ S, v = a ∨ v = b) ∧
    a ∈ t.val.val ∧
    b ∈ t.val.val ∧
    a ∈ u.val.val ∧
    b ∈ u.val.val

-- A single uncut-edge identification preserves
-- every lifted corner in the point's support.

theorem glueStep_lift
    [DecidableEq V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (S : Set V)
    (h3 : ∀ t : Face K, t.val.card = 3)
    {t u : SupportedFace K S}
    (h : glueStep K C S t u) :
    supportLift K C S t =
      supportLift K C S u := by

  obtain ⟨a,b,hab,hm,hS,hta,htb,hua,hub⟩ := h

  funext z

  obtain ⟨v,hv⟩ := z

  rcases hS v hv with h | h

  · subst v

    exact uncut_corner_identification
      K h3 C t.val u.val
      a b hta hua htb hub hab.symm hm

  · subst v

    have hm' : s(b,a) ∉ C := by
      rwa [Sym2.eq_swap]

    exact uncut_corner_identification
      K h3 C t.val u.val
      b a htb hub hta hua hab hm'

-- Any finite chain of actual gluing operations
-- preserves the lifted support coordinates.

theorem glueChain_lift
    [DecidableEq V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (S : Set V)
    (h3 : ∀ t : Face K, t.val.card = 3)
    {t u : SupportedFace K S}
    (h : Relation.ReflTransGen
      (glueStep K C S) t u) :
    supportLift K C S t =
      supportLift K C S u := by

  induction h with
  | refl =>
      rfl
  | tail _ hstep ih =>
      exact ih.trans
        (glueStep_lift K C S h3 hstep)

-- Exact geometric kernel:
-- equality of lifted support coordinates is
-- equivalent to a chain of uncut-edge gluings.

theorem support_kernel
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (S : Set V)
    (hn : S.Nonempty)
    (h3 : ∀ t : Face K, t.val.card = 3)
    (hc : ∀ v : V,
      (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase
        (cornerGraph K v)
        (markedAdj K C v))
    (t u : SupportedFace K S) :
    supportLift K C S t =
      supportLift K C S u ↔
    Relation.ReflTransGen
      (glueStep K C S) t u := by

  classical

  constructor

  · intro h

    by_cases htu : t = u

    · subst u
      exact Relation.ReflTransGen.refl

    obtain ⟨a,ha⟩ := hn

    have hta : a ∈ t.val.val :=
      t.property a ha

    have hua : a ∈ u.val.val :=
      u.property a ha

    have htu' : t.val ≠ u.val :=
      fun he => htu (Subtype.ext he)

    let x : Corner K a := ⟨t.val,hta⟩
    let y : Corner K a := ⟨u.val,hua⟩

    have hxy : x ≠ y := by
      intro he
      exact htu'
        (congrArg
          (fun z : Corner K a => z.val) he)

    have he :
        cutVertexOf K C t.val a hta =
        cutVertexOf K C u.val a hua :=
      congrFun h ⟨a,ha⟩

    by_cases hb : ∃ b ∈ S, b ≠ a

    -- Support contains at least two vertices.
    -- Distinct incident faces then share exactly
    -- one radial edge containing the support.

    · obtain ⟨b,hb,hba⟩ := hb

      have htb : b ∈ t.val.val :=
        t.property b hb

      have hub : b ∈ u.val.val :=
        u.property b hb

      have hm : s(a,b) ∉ C := by

        intro hm'

        exact
          marked_corner_separated
            K C hc hcase
            t.val u.val htu'
            a b hta hua htb hub
            hba hm' he

      apply Relation.ReflTransGen.single

      refine ⟨a,b,hba.symm,hm,?_,
        hta,htb,hua,hub⟩

      intro v hv

      by_cases hva : v = a

      · exact Or.inl hva

      · right

        exact shared_radial_unique
          K h3 a x y hxy
          v b hva hba
          (t.property v hv) htb
          (u.property v hv) hub

    -- Singleton support: all identifications
    -- are exactly reachability in the actual
    -- cut corner graph.

    · have hall : ∀ v ∈ S, v = a := by

        intro v hv

        by_contra hne

        exact hb ⟨v,hv,hne⟩

      have hq :
          (cutGraph K C a).connectedComponentMk x =
          (cutGraph K C a).connectedComponentMk y :=
        sigma_mk_injective
          (β := fun v : V =>
            (cutGraph K C v).ConnectedComponent)
          (i := a) he

      have hr :
          (cutGraph K C a).Reachable x y :=
        ConnectedComponent.exact hq

      let f : Corner K a → SupportedFace K S :=
        fun z => ⟨z.val,by
          intro v hv
          rw [hall v hv]
          exact z.property⟩

      have hmap
          (z z' : Corner K a)
          (hadj : (cutGraph K C a).Adj z z') :
          glueStep K C S (f z) (f z') := by

        obtain ⟨_,w,hw,hm,hwz,hwz'⟩ :=
          (cut_graph_adj K h3 C a z z').mp hadj

        exact ⟨a,w,hw.symm,hm,
          (fun v hv => Or.inl (hall v hv)),
          z.property,hwz,
          z'.property,hwz'⟩

      have hr' :
          Relation.ReflTransGen
            (cutGraph K C a).Adj x y :=
        (SimpleGraph.reachable_iff_reflTransGen
          (G := cutGraph K C a) x y).mp hr

      have hp :=
        Relation.ReflTransGen.lift f hmap hr'

      exact hp

  · intro h

    exact glueChain_lift K C S h3 h

-- Every actual gluing chain is an equality in
-- the quotient by elementary gluing.

theorem glueChain_quot
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (S : Set V)
    {t u : SupportedFace K S}
    (h : Relation.ReflTransGen
      (glueStep K C S) t u) :
    Quot.mk (glueStep K C S) t =
      Quot.mk (glueStep K C S) u := by

  induction h with

  | refl =>
      rfl

  | tail _ hstep ih =>
      exact ih.trans (Quot.sound hstep)

-- The quotient of the actual geometric support
-- identifications is exactly the realized image.

theorem support_quotient_equiv
    [Fintype V]
    (K : Set (Finset V))
    (C : Set (Sym2 V))
    (S : Set V)
    (hn : S.Nonempty)
    (h3 : ∀ t : Face K, t.val.card = 3)
    (hc : ∀ v : V,
      (cornerGraph K v).Connected)
    (hcase : ∀ v ∈ cutVertexSet C,
      LocalCutCase
        (cornerGraph K v)
        (markedAdj K C v)) :
    Nonempty
      (Quot (glueStep K C S) ≃
        ↥(Set.range (supportLift K C S))) := by

  classical

  let F :
      Quot (glueStep K C S) →
        ↥(Set.range (supportLift K C S)) :=
    Quot.lift
      (fun t => ⟨supportLift K C S t,⟨t,rfl⟩⟩)
      (by
        intro t u h
        apply Subtype.ext
        exact glueStep_lift K C S h3 h)

  have hi : Function.Injective F := by

    intro p q h

    obtain ⟨t, rfl⟩ := Quot.exists_rep p
    obtain ⟨u, rfl⟩ := Quot.exists_rep q

    have he :
        supportLift K C S t =
        supportLift K C S u :=
      congrArg
        (fun z : ↥(Set.range
          (supportLift K C S)) => z.val) h

    have hr :=
      (support_kernel
        K C S hn h3 hc hcase t u).mp he

    exact glueChain_quot K C S hr

  have hs : Function.Surjective F := by

    intro z

    obtain ⟨t,ht⟩ := z.property

    refine ⟨Quot.mk (glueStep K C S) t,
      Subtype.ext ?_⟩

    exact ht

  exact ⟨Equiv.ofBijective F ⟨hi,hs⟩⟩

end

end ConvergencePLKernel

#print axioms ConvergencePLKernel.SupportedFace

#print axioms ConvergencePLKernel.supportLift

#print axioms ConvergencePLKernel.glueStep

#print axioms ConvergencePLKernel.glueStep_lift

#print axioms ConvergencePLKernel.glueChain_lift

#print axioms ConvergencePLKernel.support_kernel

#print axioms ConvergencePLKernel.glueChain_quot

#print axioms ConvergencePLKernel.support_quotient_equiv
