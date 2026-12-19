/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlCellSearch

/-!
# Deciding exact feedback transformations and their finest partition

On a restorable domain, checkResult is equivalent to existence of an
embedded controller of arbitrary duration. The same pair tables compute
the connected components without forming the product of all choices.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X O A : Type} [Fintype X] [DecidableEq X] [DecidableEq O]
  (E : EditAction X A) (alphabet : List A) (all : ∀ a, a ∈ alphabet)
  (sense : X → O) (D : Finset X)

def reportRow (sep : Finset (X × X)) (x y : D) (f : D → X) (z : D) :=
  if (x.val, z.val) ∉ sep ∨ (y.val, z.val) ∉ sep then f z else z.val

/-- Test an exact transformation, with arbitrary finite completion time. -/
def checkResult (f : D → X) :=
  let sep := E.distinguish alphabet sense
  decide (∀ x y : D, reportRow D sep x y f ∈ E.pairTable alphabet D sep x y)

/-- Candidate dependencies from one table. -/
def rowEdges (rows : Finset (D → X)) :=
  Table.distinctEdges (V := fun _ => X) rows

/-- Pool the dependencies before taking connected components. -/
def resultEdges :=
  let sep := E.distinguish alphabet sense
  (Finset.univ : Finset (D × D)).biUnion fun p =>
    rowEdges D (E.pairTable alphabet D sep p.1 p.2)

def resultBlocks := Saturate.connectedPairs (E.resultEdges alphabet sense D)

include all

theorem reportRow_eq (x y : D) (f : D → X) :
    reportRow D (E.distinguish alphabet sense) x y f = E.restrictRow sense ↑D x y f := by
  classical
  funext z
  have l := E.indist_iff alphabet all sense x.val z.val
  have r := E.indist_iff alphabet all sense y.val z.val
  unfold reportRow restrictRow
  by_cases p : E.indist sense x.val z.val
  · rw [ite_eq_left (.inl (l.mpr p)), ite_eq_left (.inl p)]
  by_cases q : E.indist sense y.val z.val
  · rw [ite_eq_left (.inr (r.mpr q)), ite_eq_left (.inr q)]
  · rw [ite_eq_right (not_or.mpr ⟨mt l.mp p, mt r.mp q⟩),
      ite_eq_right (show z ∉ E.cohort sense ↑D x ∪ E.cohort sense ↑D y from not_or.mpr ⟨p, q⟩)]

omit all [Fintype X] in
theorem mem_rowEdges (rows : Finset (D → X)) (i j : D) :
    (i, j) ∈ rowEdges D rows ↔ RigidLink (V := fun _ => X) ↑rows i j :=
  Table.mem_distinctEdges (V := fun _ => X) rows i j

theorem mem_resultEdges (i j : D) :
    (i, j) ∈ E.resultEdges alphabet sense D ↔ E.rowLink sense ↑D i j := by
  simp only [resultEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists,
    mem_rowEdges, E.pairTable_eq alphabet all, rowLink]
  rfl

variable [Nonempty A] (ready : E.canRestore alphabet D = true)
include ready

theorem checkResult_iff (f : D → X) :
    E.checkResult alphabet sense D f = true ↔ f ∈ E.results sense ↑D := by
  have h := (E.canRestore_iff alphabet all D).mp ready
  rw [checkResult, decide_eq_true_eq, h.results_iff_pairs]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [E.reportRow_eq alphabet all, E.pairFits_iff, ← E.pairTable_eq alphabet all]
  rfl

/-- Direct test against the original embedded circuit semantics. -/
theorem checkResult_circuit_iff (f : D → X) :
    E.checkResult alphabet sense D f = true ↔
      ∃ n, ∃ (M : Type) (C : Embedded.Circuit M O A), ∀ x : D,
        (Embedded.atTime (E.feedback sense) C x.val n).plant = f x := by
  rw [E.checkResult_iff alphabet all sense D ready, results, Embedded.Plant.anytime_iff]
  simp only [Embedded.Plant.mem_menu_iff, id_eq]
  rfl

theorem mem_resultBlocks (i j : D) :
    (i, j) ∈ E.resultBlocks alphabet sense D ↔ j ∈ block (E.results sense ↑D) i := by
  have h := (E.canRestore_iff alphabet all D).mp ready
  exact (Saturate.mem_connectedPairs _ _ (E.mem_resultEdges alphabet all sense D) i j).trans
    (h.block_rows_iff sense i j).symm

/-- All independent cuts, including ones that split an observation class. -/
theorem result_cut_iff (B : Set D) :
    Cut (E.results sense ↑D) B ↔
      ∀ i ∈ B, ∀ j : D, (i, j) ∈ E.resultBlocks alphabet sense D → j ∈ B := by
  rw [cut_iff (finiteCharacter_of_finite _)]
  simp only [E.mem_resultBlocks alphabet all sense D ready]
  rfl

end Rati.Physics.EditAction
