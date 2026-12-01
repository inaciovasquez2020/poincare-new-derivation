import Poincare.Move41CombinatorialFoundation
import Mathlib.Tactic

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

#print axioms Poincare.shelling_sameTetVertices_iff
#print axioms Poincare.shelling_mem_erase_exact
#print axioms Poincare.shellingSupports_erase
#print axioms Poincare.shellingSupports_cons
#print axioms Poincare.shellingSupports_move23
#print axioms Poincare.shellingSupports_move32
#print axioms Poincare.shellingSupports_move41
