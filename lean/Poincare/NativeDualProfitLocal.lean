import Poincare.NativeContractionCount
import Poincare.GlobalPhiSupportDegreeGap
import Mathlib.Tactic

namespace Poincare.NativeResidual

open ResidualClosureBridge

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

private def full6
    (C : Finset Nat → Prop)
    (a b c d : Nat) : Prop :=
  ¬ C (edge a b) ∧
  ¬ C (edge a c) ∧
  ¬ C (edge a d) ∧
  ¬ C (edge b c) ∧
  ¬ C (edge b d) ∧
  ¬ C (edge c d)

private theorem full_six
    (C : Finset Nat → Prop)
    (a b c d : Nat)
    (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    FullResidual C (⟨a,b,c,d⟩ : Tet) ↔
      full6 C a b c d := by

  unfold full6

  constructor
  · intro h
    exact ⟨
      h a (by simp [Tet.verts])
        b (by simp [Tet.verts]) hab,
      h a (by simp [Tet.verts])
        c (by simp [Tet.verts]) hac,
      h a (by simp [Tet.verts])
        d (by simp [Tet.verts]) had,
      h b (by simp [Tet.verts])
        c (by simp [Tet.verts]) hbc,
      h b (by simp [Tet.verts])
        d (by simp [Tet.verts]) hbd,
      h c (by simp [Tet.verts])
        d (by simp [Tet.verts]) hcd⟩

  · intro h x hx y hy hxy
    simp [Tet.verts] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      simp_all [edge_comm]




/-- Two or more fully residual fine tetrahedra
    guarantee strict local junction descent. -/
theorem strict_residual_contraction_local
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hde : ¬ Resolved (s.replace K) S
      (edge s.d s.e))
    (htwo :
      2 ≤ junctionCount (Resolved (s.replace K) S)
        [s.newTet₀,s.newTet₁,s.newTet₂]) :
    junctionCount (Resolved (s.replace K) S)
      [s.leftTet,s.rightTet] + 1 ≤
    junctionCount (Resolved (s.replace K) S)
      [s.newTet₀,s.newTet₁,s.newTet₂] := by

  classical

  let D := Resolved (s.replace K) S

  change ¬ D (edge s.d s.e) at hde

  change 2 ≤ junctionCount D
    [s.newTet₀,s.newTet₁,s.newTet₂] at htwo

  change junctionCount D [s.leftTet,s.rightTet] + 1 ≤
    junctionCount D [s.newTet₀,s.newTet₁,s.newTet₂]

  have hd := s.distinct
  simp at hd

  rcases hd with
    ⟨⟨hab,hac,had,hae⟩,
     ⟨hbc,hbd,hbe⟩,
     ⟨hcd,hce⟩,hde'⟩

  have hleft :
      FullResidual D s.leftTet ↔
      full6 D s.a s.b s.c s.d :=
    full_six D _ _ _ _
      hab hac had hbc hbd hcd

  have hright :
      FullResidual D s.rightTet ↔
      full6 D s.a s.b s.c s.e :=
    full_six D _ _ _ _
      hab hac hae hbc hbe hce

  have hn₀ :
      FullResidual D s.newTet₀ ↔
      full6 D s.a s.b s.d s.e :=
    full_six D _ _ _ _
      hab had hae hbd hbe hde'

  have hn₁ :
      FullResidual D s.newTet₁ ↔
      full6 D s.a s.c s.d s.e :=
    full_six D _ _ _ _
      hac had hae hcd hce hde'

  have hn₂ :
      FullResidual D s.newTet₂ ↔
      full6 D s.b s.c s.d s.e :=
    full_six D _ _ _ _
      hbc hbd hbe hcd hce hde'

  have hBoth :
      FullResidual D s.leftTet →
      FullResidual D s.rightTet →
      FullResidual D s.newTet₀ ∧
      FullResidual D s.newTet₁ ∧
      FullResidual D s.newTet₂ := by

    intro hh hg

    have h := hleft.mp hh
    have g := hright.mp hg

    unfold full6 at h g

    obtain ⟨hab0,hac0,had0,hbc0,hbd0,hcd0⟩ := h
    obtain ⟨_,_,hae0,_,hbe0,hce0⟩ := g

    exact ⟨
      hn₀.mpr
        ⟨hab0,had0,hae0,hbd0,hbe0,hde⟩,
      hn₁.mpr
        ⟨hac0,had0,hae0,hcd0,hce0,hde⟩,
      hn₂.mpr
        ⟨hbc0,hbd0,hbe0,hcd0,hce0,hde⟩⟩


  by_cases hL : FullResidual D s.leftTet
  · by_cases hR : FullResidual D s.rightTet
    · obtain ⟨h0,h1,h2⟩ := hBoth hL hR
      simp [junctionCount,hL,hR,h0,h1,h2]
    · have hsmall :
          junctionCount D [s.leftTet,s.rightTet] = 1 := by
        simp [junctionCount,hL,hR]
      omega
  · have hsmall :
        junctionCount D [s.leftTet,s.rightTet] ≤ 1 := by
      by_cases hR : FullResidual D s.rightTet <;>
        simp [junctionCount,hL,hR]
    omega


/-- Strict local junction descent survives global
    least-closure recomputation. -/
theorem strict_native_contraction_junction
    {K : Triangulation}
    (hc : ClosedTriangulationCore K)
    (s : Move23Site)
    (hl : s.LegalIn K)
    (S : Finset Nat → Prop)
    (hde : ¬ Resolved (s.replace K) S
      (edge s.d s.e))
    (htwo :
      2 ≤ junctionCount (Resolved (s.replace K) S)
        [s.newTet₀,s.newTet₁,s.newTet₂]) :
    junctionCount (Resolved K S) K.tets + 1 ≤
      junctionCount (Resolved (s.replace K) S)
        (s.replace K).tets := by

  classical

  let C := Resolved K S
  let D := Resolved (s.replace K) S

  change junctionCount C K.tets + 1 ≤
    junctionCount D (s.replace K).tets

  have hclosure :
      ∀ f, D f → C f :=
    (native_residual_diagonal_contraction
      hc s hl S hde).1

  have hanti :=
    junctionCount_antitone C D K.tets hclosure

  have hlocal :=
    strict_residual_contraction_local
      hc s hl S hde htwo

  change
    junctionCount D [s.leftTet,s.rightTet] + 1 ≤
      junctionCount D
        [s.newTet₀,s.newTet₁,s.newTet₂]
    at hlocal

  have hsplit :
      junctionCount D K.tets =
      junctionCount D (s.unchangedTets K) +
      junctionCount D [s.leftTet,s.rightTet] := by
    exact
      (hc.move23Site_unchanged_filter_length_add_local_eq
        s hl (FullResidual D)
        (fun _ _ hh =>
          fullResidual_sameTet D hh)).symm

  have happ (L M : List Tet) :
      junctionCount D (L ++ M) =
        junctionCount D L + junctionCount D M := by
    simp only [junctionCount,List.filter_append,
      List.length_append]

  have hnew :
      junctionCount D (s.replace K).tets =
      junctionCount D
        [s.newTet₀,s.newTet₁,s.newTet₂] +
      junctionCount D (s.unchangedTets K) := by
    rw [s.replace_tets_eq K]
    exact happ
      [s.newTet₀,s.newTet₁,s.newTet₂]
      (s.unchangedTets K)

  omega


end Poincare.NativeResidual

#print axioms Poincare.NativeResidual.strict_residual_contraction_local
#print axioms Poincare.NativeResidual.strict_native_contraction_junction
