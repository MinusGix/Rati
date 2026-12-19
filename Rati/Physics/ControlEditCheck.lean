/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlEditSplit
public import Rati.Physics.ControlWordSearch
public import Rati.Physics.ControlClosedCompute
import Mathlib.Data.Fintype.BigOperators

/-!
# Deciding and synthesizing independent word actions

Compute the transformation monoid with shortest representatives. The
same table tests both masks of every command, for every proposed cut.
In particular a mask need not itself be a named edit.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A : Type} (E : EditAction X A) (d : X → X → X)

/-- Locality and rectangularity allow the mask to be tested on equal
input pairs. This leaves two ordinary transformation membership queries. -/
theorem actions_split_iff_masks :
    E.actions.Split d ↔
      (∀ x, d x x = x) ∧ (∀ x y z t, d (d x y) (d z t) = d x t) ∧
        ∀ a, (∀ x y, E.move (d x y) a = d (E.move x a) (E.move y a)) ∧
          (∃ k, E.execute k = fun x => d (E.move x a) x) ∧
          (∃ k, E.execute k = fun x => d x (E.move x a)) := by
  constructor
  · intro h
    refine ⟨h.diag, h.rect, fun a => ⟨h.preserve [a] (), ?_, ?_⟩⟩
    · obtain ⟨k, eq⟩ := h.merge [a] []
      exact ⟨k, funext (eq ())⟩
    · obtain ⟨k, eq⟩ := h.merge [] [a]
      exact ⟨k, funext (eq ())⟩
  · rintro ⟨diag, rect, each⟩
    apply (E.actions_split_iff d).mpr
    refine ⟨diag, rect, fun a => ?_⟩
    obtain ⟨pres, ⟨k, l⟩, ⟨m, r⟩⟩ := each a
    refine ⟨pres, ⟨k, fun x y => ?_⟩, ⟨m, fun x y => ?_⟩⟩
    · simp only [l, pres, rect]; rfl
    · simp only [r, pres, rect]; rfl

/-- With idempotence, two three-input tests suffice for the rectangular law. -/
theorem rectangular_iff :
    ((∀ x, d x x = x) ∧ (∀ x y z, d (d x y) z = d x z ∧ d x (d y z) = d x z)) ↔
    ((∀ x, d x x = x) ∧ (∀ x y z t, d (d x y) (d z t) = d x t)) := by
  refine and_congr_right fun diag => ?_
  constructor
  · intro ok x y z t
    rw [(ok x y _).1, (ok x z t).2]
  · intro ok x y z
    exact ⟨by simpa only [diag] using ok x y z z, by simpa only [diag] using ok x x y z⟩

variable [Fintype X] [DecidableEq X] (alphabet : List A)

/-- Keep one shortest word per distinct whole-state transformation. -/
def actionWords : List (List A) :=
  EditFactors.Search.explore E.execute alphabet (Fintype.card X ^ Fintype.card X - 1) [[]]

def transformations := ((E.actionWords alphabet).map E.execute).toFinset

def implement? (f : X → X) : Option (List A) :=
  ((E.actionWords alphabet).filter (fun w => E.execute w = f)).argmin List.length

variable (all : ∀ a, a ∈ alphabet)
include all

theorem action_representative (w : List A) :
    ∃ u ∈ E.actionWords alphabet, u.length ≤ w.length ∧ E.execute u = E.execute w := by
  have stable : EditFactors.Stable E.execute := by
    intro u v eq t
    funext x
    rw [execute_append, execute_append, eq]
  apply EditFactors.Search.representative _ _ all stable
  rw [Fintype.card_fun]
  omega

theorem mem_transformations (f : X → X) :
    f ∈ E.transformations alphabet ↔ ∃ w, E.execute w = f := by
  simp only [transformations, List.mem_toFinset, List.mem_map]
  constructor
  · exact fun ⟨_, _, hit⟩ => ⟨_, hit⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨u, hu, _, eq⟩ := E.action_representative alphabet all w
    exact ⟨u, hu, eq⟩

theorem implement_some (f : X → X) (u : List A)
    (ok : E.implement? alphabet f = some u) :
    E.execute u = f ∧ ∀ w, E.execute w = f → u.length ≤ w.length := by
  unfold implement? at ok
  have found := List.mem_filter.mp (List.argmin_mem (Option.mem_def.mpr ok))
  refine ⟨of_decide_eq_true found.2, fun w hit => ?_⟩
  obtain ⟨v, hv, le, eq⟩ := E.action_representative alphabet all w
  exact (List.le_of_mem_argmin (List.mem_filter.mpr ⟨hv, decide_eq_true (eq.trans hit)⟩)
    (Option.mem_def.mpr ok)).trans le

theorem implement_none (f : X → X) :
    E.implement? alphabet f = none ↔ ¬ ∃ w, E.execute w = f := by
  simp only [← E.mem_transformations alphabet all, implement?, List.argmin_eq_none,
    List.eq_nil_iff_forall_not_mem, List.mem_filter, decide_eq_true_eq, transformations,
    List.mem_toFinset, List.mem_map, not_exists, not_and]

omit all in
def acceptsMasks (table : Finset (X → X)) : Bool :=
  decide ((∀ x, d x x = x) ∧ (∀ x y z, d (d x y) z = d x z ∧ d x (d y z) = d x z)) &&
    alphabet.all fun a => decide
      ((∀ x y, E.move (d x y) a = d (E.move x a) (E.move y a)) ∧
      (fun x => d (E.move x a) x) ∈ table ∧ (fun x => d x (E.move x a)) ∈ table)

/-- Pass this to Test.splits, Test.factors and Test.compatible to
compute the physical splits, central atoms and existence of a product. -/
def actionTest : E.actions.Test :=
  let table := E.transformations alphabet
  ⟨fun d => E.acceptsMasks d alphabet table, by
    intro c
    simp only [table, acceptsMasks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      E.mem_transformations alphabet all, actions_split_iff_masks, rectangular_iff]
    rw [and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h a => h a (all a), fun h a _ => h a⟩⟩

end Rati.Physics.EditAction
