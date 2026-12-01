import Poincare.Move23ClosedCorePreservation
import Poincare.Move23GeometricCarrierHomeomorph
import Poincare.Move32TopologyPreservingDescent
import Poincare.Move41TopologyPreservingDescent

namespace Poincare

/-- An actual legal bistellar step between closed triangulation cores.
The 1→4 case is the inverse of a certified legal 4→1 replacement,
not the placeholder global `applyMoveImpl`. -/
inductive CertifiedPachnerStep : Triangulation → Triangulation → Prop where
  | move23 {K : Triangulation}
      (hcore : ClosedTriangulationCore K)
      (s : Move23Site) (hlegal : s.LegalIn K) :
      CertifiedPachnerStep K (s.replace K)
  | move32 {K : Triangulation}
      (hcore : ClosedTriangulationCore K)
      (s : Move32Site) (hlegal : s.LegalIn K) :
      CertifiedPachnerStep K (s.replace K)
  | move41 {K : Triangulation}
      (hcore : ClosedTriangulationCore K)
      (s : Move41Site) (hlegal : s.LegalIn K) :
      CertifiedPachnerStep K (s.replace K)
  | move14 {K : Triangulation}
      (hcore : ClosedTriangulationCore K)
      (s : Move41Site) (hlegal : s.LegalIn K) :
      CertifiedPachnerStep (s.replace K) K

theorem CertifiedPachnerStep.homeomorphic
    {K L : Triangulation} (h : CertifiedPachnerStep K L) :
    Nonempty
      (triangulationTopologicalGeometricCarrier K ≃ₜ
        triangulationTopologicalGeometricCarrier L) := by
  cases h with
  | move23 hcore s hlegal =>
      exact ⟨hcore.move23GeometricCarrierHomeomorph s hlegal⟩
  | move32 hcore s hlegal =>
      exact ⟨hcore.move32GeometricCarrierHomeomorph s hlegal⟩
  | move41 hcore s hlegal =>
      exact ⟨hcore.move41GeometricCarrierHomeomorph s hlegal⟩
  | move14 hcore s hlegal =>
      exact ⟨(hcore.move41GeometricCarrierHomeomorph s hlegal).symm⟩

/-- Arbitrary finite legal Pachner histories, including vertex insertion
and any temporary increase in the nonnegative supported defect. -/
inductive CertifiedPachnerPath : Triangulation → Triangulation → Prop where
  | refl (K : Triangulation) : CertifiedPachnerPath K K
  | snoc {K L M : Triangulation}
      (hpath : CertifiedPachnerPath K L)
      (hstep : CertifiedPachnerStep L M) :
      CertifiedPachnerPath K M

theorem CertifiedPachnerPath.homeomorphic
    {K L : Triangulation} (h : CertifiedPachnerPath K L) :
    Nonempty
      (triangulationTopologicalGeometricCarrier K ≃ₜ
        triangulationTopologicalGeometricCarrier L) := by
  induction h with
  | refl =>
      exact ⟨Homeomorph.refl _⟩
  | snoc hpath hstep ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨f⟩ := hstep.homeomorphic
      exact ⟨e.trans f⟩

end Poincare


namespace Poincare.JIIDU16Audit
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def s1 : Move41Site := ⟨0, 1, 4, 6, 16, by decide⟩


def k1 : Triangulation := { tets := [
  ⟨0, 1, 4, 16⟩,
  ⟨0, 1, 6, 16⟩,
  ⟨0, 4, 6, 16⟩,
  ⟨1, 4, 6, 16⟩,
  ⟨0, 1, 4, 9⟩,
  ⟨0, 1, 6, 14⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 4, 6, 7⟩,
  ⟨0, 4, 7, 9⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 6, 7, 14⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 4, 9⟩,
  ⟨1, 3, 4, 13⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 4, 6, 13⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }


def k0 : Triangulation := s1.replace k1

private theorem core1 : ClosedTriangulationCore k1 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simp only [← sameTetVerticesBool_eq_true_iff]
    decide
  · have hcheck : ∀ t ∈ k1.tets, ∀ a ∈ t.verts, ∀ b ∈ t.verts,
        ∀ c ∈ t.verts, [a,b,c].Nodup →
        (k1.tets.filter (fun t => a ∈ t.verts ∧ b ∈ t.verts ∧ c ∈ t.verts)).length = 2 := by
      decide
    intro a b c hn hex
    obtain ⟨t, ht, ha, hb, hc⟩ := hex
    exact hcheck t ht a ha b hb c hc hn

private theorem legal1 : s1.LegalIn k1 := by
  refine ⟨core1, ?_, ?_, ?_, ?_⟩
  · decide
  · simp only [← sameTetVerticesBool_eq_true_iff]
    decide
  · simp only [← sameTetVerticesBool_eq_true_iff]
    decide
  · simp only [← sameTetVerticesBool_eq_true_iff]
    decide

private theorem step1 : CertifiedPachnerStep k0 k1 :=
  CertifiedPachnerStep.move14 core1 s1 legal1

private theorem path1 : CertifiedPachnerPath k0 k1 :=
  CertifiedPachnerPath.snoc (CertifiedPachnerPath.refl k0) step1


def s2 : Move23Site := ⟨0, 1, 4, 9, 16, by decide⟩

def k2 : Triangulation := { tets := [
  ⟨0, 1, 9, 16⟩,
  ⟨0, 4, 9, 16⟩,
  ⟨1, 4, 9, 16⟩,
  ⟨0, 1, 6, 16⟩,
  ⟨0, 4, 6, 16⟩,
  ⟨1, 4, 6, 16⟩,
  ⟨0, 1, 6, 14⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 4, 6, 7⟩,
  ⟨0, 4, 7, 9⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 6, 7, 14⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 4, 9⟩,
  ⟨1, 3, 4, 13⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 4, 6, 13⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq2 : s2.replace k1 = k2 := by rfl
private theorem legal2 : s2.LegalIn k1 := by
  simp only [Move23Site.LegalIn, Move23Site.RealizedIn,
    Move23Site.SharedFaceExactlyTwo, Move23Site.NewEdgeAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step2 : CertifiedPachnerStep k1 k2 := by
  rw [← eq2]
  exact CertifiedPachnerStep.move23 core1 s2 legal2
private theorem core2 : ClosedTriangulationCore k2 := by
  rw [← eq2]
  exact core1.move23Site_replace_closedCore s2 legal2
private theorem path2 : CertifiedPachnerPath k0 k2 :=
  CertifiedPachnerPath.snoc path1 step2


def s3 : Move23Site := ⟨0, 4, 6, 7, 16, by decide⟩

def k3 : Triangulation := { tets := [
  ⟨0, 4, 7, 16⟩,
  ⟨0, 6, 7, 16⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 4, 9, 16⟩,
  ⟨1, 4, 9, 16⟩,
  ⟨0, 1, 6, 16⟩,
  ⟨1, 4, 6, 16⟩,
  ⟨0, 1, 6, 14⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 4, 7, 9⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 6, 7, 14⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 4, 9⟩,
  ⟨1, 3, 4, 13⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 4, 6, 13⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq3 : s3.replace k2 = k3 := by rfl
private theorem legal3 : s3.LegalIn k2 := by
  simp only [Move23Site.LegalIn, Move23Site.RealizedIn,
    Move23Site.SharedFaceExactlyTwo, Move23Site.NewEdgeAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step3 : CertifiedPachnerStep k2 k3 := by
  rw [← eq3]
  exact CertifiedPachnerStep.move23 core2 s3 legal3
private theorem core3 : ClosedTriangulationCore k3 := by
  rw [← eq3]
  exact core2.move23Site_replace_closedCore s3 legal3
private theorem path3 : CertifiedPachnerPath k0 k3 :=
  CertifiedPachnerPath.snoc path2 step3


def s4 : Move32Site := ⟨7, 9, 16, 0, 4⟩

def k4 : Triangulation := { tets := [
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨0, 6, 7, 16⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨1, 4, 9, 16⟩,
  ⟨0, 1, 6, 16⟩,
  ⟨1, 4, 6, 16⟩,
  ⟨0, 1, 6, 14⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 6, 7, 14⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 4, 9⟩,
  ⟨1, 3, 4, 13⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 4, 6, 13⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq4 : s4.replace k3 = k4 := by rfl
private theorem legal4 : s4.LegalIn k3 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step4 : CertifiedPachnerStep k3 k4 := by
  rw [← eq4]
  exact CertifiedPachnerStep.move32 core3 s4 legal4
private theorem core4 : ClosedTriangulationCore k4 := by
  rw [← eq4]
  exact core3.move32Site_replace_closedCore s4 legal4
private theorem path4 : CertifiedPachnerPath k0 k4 :=
  CertifiedPachnerPath.snoc path3 step4


def s5 : Move23Site := ⟨0, 1, 6, 14, 16, by decide⟩

def k5 : Triangulation := { tets := [
  ⟨0, 1, 14, 16⟩,
  ⟨0, 6, 14, 16⟩,
  ⟨1, 6, 14, 16⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨0, 6, 7, 16⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨1, 4, 9, 16⟩,
  ⟨1, 4, 6, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 6, 7, 14⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 4, 9⟩,
  ⟨1, 3, 4, 13⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 4, 6, 13⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq5 : s5.replace k4 = k5 := by rfl
private theorem legal5 : s5.LegalIn k4 := by
  simp only [Move23Site.LegalIn, Move23Site.RealizedIn,
    Move23Site.SharedFaceExactlyTwo, Move23Site.NewEdgeAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step5 : CertifiedPachnerStep k4 k5 := by
  rw [← eq5]
  exact CertifiedPachnerStep.move23 core4 s5 legal5
private theorem core5 : ClosedTriangulationCore k5 := by
  rw [← eq5]
  exact core4.move23Site_replace_closedCore s5 legal5
private theorem path5 : CertifiedPachnerPath k0 k5 :=
  CertifiedPachnerPath.snoc path4 step5


def s6 : Move32Site := ⟨7, 14, 16, 0, 6⟩

def k6 : Triangulation := { tets := [
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨0, 1, 14, 16⟩,
  ⟨1, 6, 14, 16⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨1, 4, 9, 16⟩,
  ⟨1, 4, 6, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 4, 9⟩,
  ⟨1, 3, 4, 13⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 4, 6, 13⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq6 : s6.replace k5 = k6 := by rfl
private theorem legal6 : s6.LegalIn k5 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step6 : CertifiedPachnerStep k5 k6 := by
  rw [← eq6]
  exact CertifiedPachnerStep.move32 core5 s6 legal6
private theorem core6 : ClosedTriangulationCore k6 := by
  rw [← eq6]
  exact core5.move32Site_replace_closedCore s6 legal6
private theorem path6 : CertifiedPachnerPath k0 k6 :=
  CertifiedPachnerPath.snoc path5 step6


def s7 : Move23Site := ⟨1, 4, 9, 3, 16, by decide⟩

def k7 : Triangulation := { tets := [
  ⟨1, 4, 3, 16⟩,
  ⟨1, 9, 3, 16⟩,
  ⟨4, 9, 3, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨0, 1, 14, 16⟩,
  ⟨1, 6, 14, 16⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨1, 4, 6, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 4, 13⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 4, 6, 13⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq7 : s7.replace k6 = k7 := by rfl
private theorem legal7 : s7.LegalIn k6 := by
  simp only [Move23Site.LegalIn, Move23Site.RealizedIn,
    Move23Site.SharedFaceExactlyTwo, Move23Site.NewEdgeAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step7 : CertifiedPachnerStep k6 k7 := by
  rw [← eq7]
  exact CertifiedPachnerStep.move23 core6 s7 legal7
private theorem core7 : ClosedTriangulationCore k7 := by
  rw [← eq7]
  exact core6.move23Site_replace_closedCore s7 legal7
private theorem path7 : CertifiedPachnerPath k0 k7 :=
  CertifiedPachnerPath.snoc path6 step7


def s8 : Move23Site := ⟨1, 3, 4, 13, 16, by decide⟩

def k8 : Triangulation := { tets := [
  ⟨1, 3, 13, 16⟩,
  ⟨1, 4, 13, 16⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨1, 9, 3, 16⟩,
  ⟨4, 9, 3, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨0, 1, 14, 16⟩,
  ⟨1, 6, 14, 16⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨1, 4, 6, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 4, 6, 13⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq8 : s8.replace k7 = k8 := by rfl
private theorem legal8 : s8.LegalIn k7 := by
  simp only [Move23Site.LegalIn, Move23Site.RealizedIn,
    Move23Site.SharedFaceExactlyTwo, Move23Site.NewEdgeAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step8 : CertifiedPachnerStep k7 k8 := by
  rw [← eq8]
  exact CertifiedPachnerStep.move23 core7 s8 legal8
private theorem core8 : ClosedTriangulationCore k8 := by
  rw [← eq8]
  exact core7.move23Site_replace_closedCore s8 legal8
private theorem path8 : CertifiedPachnerPath k0 k8 :=
  CertifiedPachnerPath.snoc path7 step8


def s9 : Move32Site := ⟨6, 13, 16, 1, 4⟩

def k9 : Triangulation := { tets := [
  ⟨6, 13, 16, 1⟩,
  ⟨6, 13, 16, 4⟩,
  ⟨1, 3, 13, 16⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨1, 9, 3, 16⟩,
  ⟨4, 9, 3, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨0, 1, 14, 16⟩,
  ⟨1, 6, 14, 16⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 6, 13, 14⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq9 : s9.replace k8 = k9 := by rfl
private theorem legal9 : s9.LegalIn k8 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step9 : CertifiedPachnerStep k8 k9 := by
  rw [← eq9]
  exact CertifiedPachnerStep.move32 core8 s9 legal9
private theorem core9 : ClosedTriangulationCore k9 := by
  rw [← eq9]
  exact core8.move32Site_replace_closedCore s9 legal9
private theorem path9 : CertifiedPachnerPath k0 k9 :=
  CertifiedPachnerPath.snoc path8 step9


def s10 : Move32Site := ⟨13, 14, 16, 1, 6⟩

def k10 : Triangulation := { tets := [
  ⟨13, 14, 16, 1⟩,
  ⟨13, 14, 16, 6⟩,
  ⟨6, 13, 16, 4⟩,
  ⟨1, 3, 13, 16⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨1, 9, 3, 16⟩,
  ⟨4, 9, 3, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨0, 1, 14, 16⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 3, 13, 14⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq10 : s10.replace k9 = k10 := by rfl
private theorem legal10 : s10.LegalIn k9 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step10 : CertifiedPachnerStep k9 k10 := by
  rw [← eq10]
  exact CertifiedPachnerStep.move32 core9 s10 legal10
private theorem core10 : ClosedTriangulationCore k10 := by
  rw [← eq10]
  exact core9.move32Site_replace_closedCore s10 legal10
private theorem path10 : CertifiedPachnerPath k0 k10 :=
  CertifiedPachnerPath.snoc path9 step10


def s11 : Move32Site := ⟨3, 14, 16, 1, 13⟩

def k11 : Triangulation := { tets := [
  ⟨3, 14, 16, 1⟩,
  ⟨3, 14, 16, 13⟩,
  ⟨13, 14, 16, 6⟩,
  ⟨6, 13, 16, 4⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨1, 9, 3, 16⟩,
  ⟨4, 9, 3, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨0, 1, 14, 16⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 1, 10, 14⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq11 : s11.replace k10 = k11 := by rfl
private theorem legal11 : s11.LegalIn k10 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step11 : CertifiedPachnerStep k10 k11 := by
  rw [← eq11]
  exact CertifiedPachnerStep.move32 core10 s11 legal11
private theorem core11 : ClosedTriangulationCore k11 := by
  rw [← eq11]
  exact core10.move32Site_replace_closedCore s11 legal11
private theorem path11 : CertifiedPachnerPath k0 k11 :=
  CertifiedPachnerPath.snoc path10 step11


def s12 : Move23Site := ⟨0, 1, 14, 10, 16, by decide⟩

def k12 : Triangulation := { tets := [
  ⟨0, 1, 10, 16⟩,
  ⟨0, 14, 10, 16⟩,
  ⟨1, 14, 10, 16⟩,
  ⟨3, 14, 16, 1⟩,
  ⟨3, 14, 16, 13⟩,
  ⟨13, 14, 16, 6⟩,
  ⟨6, 13, 16, 4⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨1, 9, 3, 16⟩,
  ⟨4, 9, 3, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 3, 10, 14⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq12 : s12.replace k11 = k12 := by rfl
private theorem legal12 : s12.LegalIn k11 := by
  simp only [Move23Site.LegalIn, Move23Site.RealizedIn,
    Move23Site.SharedFaceExactlyTwo, Move23Site.NewEdgeAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step12 : CertifiedPachnerStep k11 k12 := by
  rw [← eq12]
  exact CertifiedPachnerStep.move23 core11 s12 legal12
private theorem core12 : ClosedTriangulationCore k12 := by
  rw [← eq12]
  exact core11.move23Site_replace_closedCore s12 legal12
private theorem path12 : CertifiedPachnerPath k0 k12 :=
  CertifiedPachnerPath.snoc path11 step12


def s13 : Move32Site := ⟨3, 10, 16, 1, 14⟩

def k13 : Triangulation := { tets := [
  ⟨3, 10, 16, 1⟩,
  ⟨3, 10, 16, 14⟩,
  ⟨0, 1, 10, 16⟩,
  ⟨0, 14, 10, 16⟩,
  ⟨3, 14, 16, 13⟩,
  ⟨13, 14, 16, 6⟩,
  ⟨6, 13, 16, 4⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨1, 9, 3, 16⟩,
  ⟨4, 9, 3, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 3, 9, 10⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq13 : s13.replace k12 = k13 := by rfl
private theorem legal13 : s13.LegalIn k12 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step13 : CertifiedPachnerStep k12 k13 := by
  rw [← eq13]
  exact CertifiedPachnerStep.move32 core12 s13 legal13
private theorem core13 : ClosedTriangulationCore k13 := by
  rw [← eq13]
  exact core12.move32Site_replace_closedCore s13 legal13
private theorem path13 : CertifiedPachnerPath k0 k13 :=
  CertifiedPachnerPath.snoc path12 step13


def s14 : Move32Site := ⟨9, 10, 16, 1, 3⟩

def k14 : Triangulation := { tets := [
  ⟨9, 10, 16, 1⟩,
  ⟨9, 10, 16, 3⟩,
  ⟨3, 10, 16, 14⟩,
  ⟨0, 1, 10, 16⟩,
  ⟨0, 14, 10, 16⟩,
  ⟨3, 14, 16, 13⟩,
  ⟨13, 14, 16, 6⟩,
  ⟨6, 13, 16, 4⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨4, 9, 3, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨7, 9, 16, 4⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 9⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq14 : s14.replace k13 = k14 := by rfl
private theorem legal14 : s14.LegalIn k13 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step14 : CertifiedPachnerStep k13 k14 := by
  rw [← eq14]
  exact CertifiedPachnerStep.move32 core13 s14 legal14
private theorem core14 : ClosedTriangulationCore k14 := by
  rw [← eq14]
  exact core13.move32Site_replace_closedCore s14 legal14
private theorem path14 : CertifiedPachnerPath k0 k14 :=
  CertifiedPachnerPath.snoc path13 step14


def s15 : Move32Site := ⟨3, 7, 16, 4, 9⟩

def k15 : Triangulation := { tets := [
  ⟨3, 7, 16, 4⟩,
  ⟨3, 7, 16, 9⟩,
  ⟨9, 10, 16, 1⟩,
  ⟨9, 10, 16, 3⟩,
  ⟨3, 10, 16, 14⟩,
  ⟨0, 1, 10, 16⟩,
  ⟨0, 14, 10, 16⟩,
  ⟨3, 14, 16, 13⟩,
  ⟨13, 14, 16, 6⟩,
  ⟨6, 13, 16, 4⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 9, 10⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq15 : s15.replace k14 = k15 := by rfl
private theorem legal15 : s15.LegalIn k14 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step15 : CertifiedPachnerStep k14 k15 := by
  rw [← eq15]
  exact CertifiedPachnerStep.move32 core14 s15 legal15
private theorem core15 : ClosedTriangulationCore k15 := by
  rw [← eq15]
  exact core14.move32Site_replace_closedCore s15 legal15
private theorem path15 : CertifiedPachnerPath k0 k15 :=
  CertifiedPachnerPath.snoc path14 step15


def s16 : Move32Site := ⟨7, 10, 16, 3, 9⟩

def k16 : Triangulation := { tets := [
  ⟨7, 10, 16, 3⟩,
  ⟨7, 10, 16, 9⟩,
  ⟨3, 7, 16, 4⟩,
  ⟨9, 10, 16, 1⟩,
  ⟨3, 10, 16, 14⟩,
  ⟨0, 1, 10, 16⟩,
  ⟨0, 14, 10, 16⟩,
  ⟨3, 14, 16, 13⟩,
  ⟨13, 14, 16, 6⟩,
  ⟨6, 13, 16, 4⟩,
  ⟨3, 4, 13, 16⟩,
  ⟨7, 14, 16, 0⟩,
  ⟨7, 14, 16, 6⟩,
  ⟨7, 9, 16, 0⟩,
  ⟨4, 6, 7, 16⟩,
  ⟨0, 1, 9, 16⟩,
  ⟨0, 1, 8, 9⟩,
  ⟨0, 1, 8, 10⟩,
  ⟨0, 2, 3, 8⟩,
  ⟨0, 2, 3, 12⟩,
  ⟨0, 2, 8, 9⟩,
  ⟨0, 2, 9, 13⟩,
  ⟨0, 2, 12, 13⟩,
  ⟨0, 3, 5, 12⟩,
  ⟨0, 3, 5, 15⟩,
  ⟨0, 3, 8, 15⟩,
  ⟨0, 5, 12, 13⟩,
  ⟨0, 5, 13, 15⟩,
  ⟨0, 7, 8, 11⟩,
  ⟨0, 7, 8, 15⟩,
  ⟨0, 7, 9, 15⟩,
  ⟨0, 7, 11, 14⟩,
  ⟨0, 8, 10, 11⟩,
  ⟨0, 9, 13, 15⟩,
  ⟨0, 10, 11, 14⟩,
  ⟨1, 2, 5, 7⟩,
  ⟨1, 2, 5, 10⟩,
  ⟨1, 2, 7, 15⟩,
  ⟨1, 2, 9, 10⟩,
  ⟨1, 2, 9, 11⟩,
  ⟨1, 2, 11, 15⟩,
  ⟨1, 5, 7, 8⟩,
  ⟨1, 5, 8, 10⟩,
  ⟨1, 7, 8, 15⟩,
  ⟨1, 8, 9, 12⟩,
  ⟨1, 8, 12, 15⟩,
  ⟨1, 9, 11, 12⟩,
  ⟨1, 11, 12, 15⟩,
  ⟨2, 3, 6, 8⟩,
  ⟨2, 3, 6, 11⟩,
  ⟨2, 3, 10, 11⟩,
  ⟨2, 3, 10, 12⟩,
  ⟨2, 4, 5, 10⟩,
  ⟨2, 4, 5, 14⟩,
  ⟨2, 4, 10, 11⟩,
  ⟨2, 4, 11, 15⟩,
  ⟨2, 4, 14, 15⟩,
  ⟨2, 5, 7, 14⟩,
  ⟨2, 6, 8, 9⟩,
  ⟨2, 6, 9, 11⟩,
  ⟨2, 7, 14, 15⟩,
  ⟨2, 9, 10, 13⟩,
  ⟨2, 10, 12, 13⟩,
  ⟨3, 4, 7, 12⟩,
  ⟨3, 4, 11, 12⟩,
  ⟨3, 4, 11, 13⟩,
  ⟨3, 5, 6, 11⟩,
  ⟨3, 5, 6, 15⟩,
  ⟨3, 5, 11, 12⟩,
  ⟨3, 6, 8, 15⟩,
  ⟨3, 7, 10, 12⟩,
  ⟨3, 10, 11, 14⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨4, 5, 8, 10⟩,
  ⟨4, 5, 8, 13⟩,
  ⟨4, 5, 12, 13⟩,
  ⟨4, 5, 12, 14⟩,
  ⟨4, 6, 7, 12⟩,
  ⟨4, 6, 12, 13⟩,
  ⟨4, 8, 10, 11⟩,
  ⟨4, 8, 11, 13⟩,
  ⟨4, 11, 12, 15⟩,
  ⟨4, 12, 14, 15⟩,
  ⟨5, 6, 9, 11⟩,
  ⟨5, 6, 9, 14⟩,
  ⟨5, 6, 13, 14⟩,
  ⟨5, 6, 13, 15⟩,
  ⟨5, 7, 8, 13⟩,
  ⟨5, 7, 13, 14⟩,
  ⟨5, 9, 11, 12⟩,
  ⟨5, 9, 12, 14⟩,
  ⟨6, 7, 10, 12⟩,
  ⟨6, 7, 10, 15⟩,
  ⟨6, 7, 14, 15⟩,
  ⟨6, 8, 9, 14⟩,
  ⟨6, 8, 14, 15⟩,
  ⟨6, 10, 12, 13⟩,
  ⟨6, 10, 13, 15⟩,
  ⟨7, 8, 11, 13⟩,
  ⟨7, 9, 10, 15⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨8, 9, 12, 14⟩,
  ⟨8, 12, 14, 15⟩,
  ⟨9, 10, 13, 15⟩
] }

private theorem eq16 : s16.replace k15 = k16 := by rfl
private theorem legal16 : s16.LegalIn k15 := by
  simp only [Move32Site.LegalIn, Move32Site.RealizedIn,
    Move32Site.SharedEdgeExactlyThree, Move32Site.SourceFaceAbsent,
    ← sameTetVerticesBool_eq_true_iff]
  decide
private theorem step16 : CertifiedPachnerStep k15 k16 := by
  rw [← eq16]
  exact CertifiedPachnerStep.move32 core15 s16 legal16
private theorem core16 : ClosedTriangulationCore k16 := by
  rw [← eq16]
  exact core15.move32Site_replace_closedCore s16 legal16
private theorem path16 : CertifiedPachnerPath k0 k16 :=
  CertifiedPachnerPath.snoc path15 step16


theorem exact_defect : PhiSupport k0 = 352 ∧ PhiSupport k16 = 348 := by decide

theorem certified_descent :
    ClosedTriangulationCore k16 ∧ CertifiedPachnerPath k0 k16 ∧
    PhiSupport k16 < PhiSupport k0 ∧
    Nonempty (triangulationTopologicalGeometricCarrier k0 ≃ₜ
      triangulationTopologicalGeometricCarrier k16) := by
  refine ⟨core16, path16, ?_, path16.homeomorphic⟩
  rw [exact_defect.1, exact_defect.2]
  decide

theorem blocker_budget (C d : Int) (h : C < d - 1) :
    4 * (C - d + 1) < 0 := by omega

theorem fresh_cone_budget (b i r : Int) (h : b + 2*i - 2 < r) :
    4 * (b - 2 - r + 2*i) < 0 := by omega

theorem boundary_cone_budget (b i r d : Int) (h : b + 2*i - 1 - d < r) :
    4 * (b - 1 - d - r + 2*i) < 0 := by omega

#print axioms exact_defect
#print axioms certified_descent
#print axioms blocker_budget
#print axioms fresh_cone_budget
#print axioms boundary_cone_budget
end Poincare.JIIDU16Audit

#print axioms Poincare.CertifiedPachnerStep.homeomorphic
#print axioms Poincare.CertifiedPachnerPath.homeomorphic
