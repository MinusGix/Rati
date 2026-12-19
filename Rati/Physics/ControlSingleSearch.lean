/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSingleRows
public import Rati.Physics.ControlCellCheck
public import Rati.Physics.ControlPeriodCheck

/-!
# Computing each class in isolation

Search only the word actions on that class. With this table in hand,
measure every period needed for that class and compute the local blocks.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X O A : Type} [Fintype X] [DecidableEq X] (E : EditAction X A)
  (alphabet : List A) (all : ∀ a, a ∈ alphabet)

/-- One representative word per response on the chosen domain. -/
def projectWords (S : Finset X) :=
  EditFactors.Search.explore (E.wordRow S) alphabet (Fintype.card X ^ S.card - 1) [[]]

include all in
theorem project_complete (S : Finset X) (w : List A) :
    ∃ u ∈ E.projectWords alphabet S, E.wordRow S u = E.wordRow S w := by
  have stable : EditFactors.Stable (E.wordRow S) := fun _ _ eq => E.wordRow_append S eq
  obtain ⟨u, hu, _, eq⟩ := EditFactors.Search.representative _ _ all stable
    (Fintype.card X ^ S.card - 1) (by rw [Fintype.card_fun, Fintype.card_coe]; omega) w
  exact ⟨u, hu, eq⟩

include all in
theorem project_period [Nonempty A] (S U : Finset X) (sub : U ⊆ S) (h : E.Restorable ↑U) :
    E.measure alphabet U (E.projectWords alphabet S) = E.period ↑U := by
  refine E.measure_eq alphabet U _ all (fun w => ?_) h
  obtain ⟨v, hv, eq⟩ := E.project_complete alphabet all S w
  exact ⟨v, hv, funext fun z => congrFun eq ⟨z.val, sub z.property⟩⟩

variable [DecidableEq O] (sense : X → O) (D : Finset X) (sep : Finset (X × X)) (x : D)

def classStarts := D.filter fun z => (x.val, z) ∉ sep

def singleRows (pool : List (List A)) : Finset (D → X) :=
  (pool.map fun w => (Embedded.Plant.Compute.tabulate
    (reportRow D sep x x (fun z => E.execute w z.val))).read).toFinset

def singleBlock (pool : List (List A)) :=
  Saturate.component (rowEdges D (E.singleRows D sep x pool)) x

include all

theorem classStarts_eq :
    ↑(classStarts D (E.distinguish alphabet sense) x) = E.cell sense ↑D x.val := by
  ext y
  simp only [classStarts, Finset.mem_coe, Finset.mem_filter, E.indist_iff alphabet all]
  rfl

theorem singleRows_eq :
    let s := E.distinguish alphabet sense
    let pool := E.projectWords alphabet (classStarts D s x)
    (E.singleRows D s x pool : Set (D → X)) = E.pairRows sense ↑D x x := by
  dsimp only
  ext f
  simp only [singleRows, Finset.mem_coe, List.mem_toFinset, List.mem_map,
    Embedded.Plant.Compute.tabulate_eq, E.reportRow_eq alphabet all, E.single_rows_iff]
  constructor
  · rintro ⟨w, _, rfl⟩
    exact ⟨⟨w, fun z hz => by simp [restrictRow, hz]⟩,
      fun z hz => by simp [restrictRow, hz]⟩
  · rintro ⟨⟨w, ok⟩, out⟩
    obtain ⟨u, hu, eq⟩ := E.project_complete alphabet all
      (classStarts D (E.distinguish alphabet sense) x) w
    refine ⟨u, hu, funext fun z => ?_⟩
    by_cases hz : z ∈ E.cohort sense ↑D x
    · have mem : z.val ∈ classStarts D (E.distinguish alphabet sense) x := by
        rw [← Finset.mem_coe, E.classStarts_eq alphabet all]
        exact ⟨z.property, hz⟩
      have good := (congrFun eq ⟨z.val, mem⟩).trans (ok z hz)
      simp [restrictRow, hz, show E.execute u z.val = f z from good]
    · simp [restrictRow, hz, out z hz]

theorem mem_singleBlock (y : D) :
    let s := E.distinguish alphabet sense
    let pool := E.projectWords alphabet (classStarts D s x)
    y ∈ E.singleBlock D s x pool ↔ y ∈ E.localBlock sense ↑D x := by
  dsimp only
  rw [singleBlock, Saturate.mem_component _ _ (mem_rowEdges D _),
    ← block_iff_rigid (finiteCharacter_of_finite _),
    E.singleRows_eq alphabet all sense D x, E.localBlock_iff]

end Rati.Physics.EditAction
