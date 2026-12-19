/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlClockGraph
public import Rati.Physics.ControlCellRows

/-!
# Recovering the local blocks in one class

With the clock condition dropped, the component of a start can be
computed from the table of blind responses on its own class alone.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X A O : Type} (E : EditAction X A) (sense : X → O) (D : Set X) (x : D)

theorem single_rows_iff (f : D → X) :
    f ∈ E.pairRows sense D x x ↔ (∃ w, E.CellMatch sense D f x w) ∧
      ∀ z ∉ E.cohort sense D x, f z = z.val := by
  rw [pairRows, Set.mem_ofPred, Set.union_self]
  exact ⟨fun ⟨⟨u, _, _, l, _⟩, out⟩ => ⟨⟨u, l⟩, out⟩,
    fun ⟨⟨w, ok⟩, out⟩ => ⟨⟨w, w, rfl, ok, ok⟩, out⟩⟩

theorem single_cut_iff (B : Set D) :
    Cut (E.pairRows sense D x x) B ↔
      ∀ f g u v, E.CellMatch sense D f x u → E.CellMatch sense D g x v →
        ∃ w, E.CellMatch sense D (splice B f g) x w := by
  constructor
  · intro cut f g u v left right
    have a := (E.pairFits_iff sense D x x f).mp ⟨u, u, rfl, left, left⟩
    have b := (E.pairFits_iff sense D x x g).mp ⟨v, v, rfl, right, right⟩
    obtain ⟨⟨w, ok⟩, _⟩ := (E.single_rows_iff sense D x _).mp (cut _ a _ b)
    refine ⟨w, fun z hz => (ok z hz).trans ?_⟩
    by_cases mem : z ∈ B <;> simp [mem, hz, restrictRow]
  · intro test f hf g hg
    obtain ⟨⟨u, l⟩, a⟩ := (E.single_rows_iff sense D x _).mp hf
    obtain ⟨⟨v, r⟩, b⟩ := (E.single_rows_iff sense D x _).mp hg
    refine (E.single_rows_iff sense D x _).mpr ⟨test f g u v l r, fun z hz => ?_⟩
    by_cases mem : z ∈ B <;> simp [mem, a z hz, b z hz]

theorem localBlock_iff [Finite X] (y : D) :
    y ∈ E.localBlock sense D x ↔ y ∈ block (E.pairRows sense D x x) x := by
  rw [block_iff (finiteCharacter_of_finite _)]
  constructor
  · intro mem B cut
    have blind : E.BlindCut sense D (B ∩ E.cohort sense D x) := by
      intro i f g u v l r
      by_cases same : E.indist sense x.val i.val
      · obtain ⟨w, good⟩ := (E.single_cut_iff sense D x B).mp cut f g u v
          (l.trans ((E.indist sense).symm same)) (r.trans ((E.indist sense).symm same))
        refine ⟨w, fun z hz => ?_⟩
        have h : z ∈ E.cohort sense D x := (E.indist sense).trans same hz
        rw [good z h]
        by_cases hz : z ∈ B
        · rw [splice_inside hz, splice_inside (Set.mem_inter hz h)]
        · rw [splice_outside hz, splice_outside (fun t : z ∈ B ∩ E.cohort sense D x => hz t.1)]
      · refine ⟨v, fun z hz => ?_⟩
        have out : z ∉ B ∩ E.cohort sense D x := fun hz' =>
          same ((E.indist sense).trans hz'.2 ((E.indist sense).symm hz))
        rw [r z hz, splice_outside out]
    have link := blind.together mem
    exact ⟨fun hx => (link.mp ⟨hx, (E.indist sense).refl _⟩).1,
      fun hy => (link.mpr ⟨hy, E.localBlock_sub sense D x mem⟩).1⟩
  · intro all
    have cut := (E.single_cut_iff sense D x _).mpr (E.blindCut_localBlock sense D x x)
    exact (all _ cut).mp ((blocks _).refl _)

end Rati.Physics.EditAction
