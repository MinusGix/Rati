/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A ceiling for inspection with shared setup

Allow a different decision on every request, even in hindsight. Pay setup
once per file with any purchases. Pay for all observations in a cheap bin
if its requests receive different actions. This bounds any diagnostic whose
decision to inspect depends on the cheap bin alone.

The certificate has two rational entries per request. A nonnegative charge
draws on the setup budget of its file. Signed transfers sum to zero within
each bin, so only a split bin can contribute to the transfer bill.
-/

@[expose] public section

namespace Rati.Bridge.InspectionOracle

open Finset

variable {I B J : Type} [Fintype I] [DecidableEq I] [DecidableEq B] [DecidableEq J]
    (block : I → B) (label : I → J) (gross : I → ℚ) (cost : B → ℚ) (fee : J → ℚ)

/-- Cheap bins with at least one purchase and at least one decline. -/
def splits (A : Finset I) := A.image label ∩ (univ \ A).image label

def expense (A : Finset I) := ∑ j ∈ splits label A, fee j

def value (A : Finset I) :=
  (∑ i ∈ A, gross i) - (∑ b ∈ A.image block, cost b) - expense label fee A

def Feasible (a t : I → ℚ) : Prop :=
  (∀ i, 0 ≤ a i) ∧
  (∀ b, ∑ i with block i = b, a i ≤ cost b) ∧
  (∀ j, (∑ i with label i = j, t i) = 0 ∧
    ∑ i with label i = j, max 0 (t i) ≤ fee j)

instance [Fintype B] [Fintype J] (a t : I → ℚ) :
    Decidable (Feasible block label cost fee a t) := by
  unfold Feasible
  infer_instance

def dual (a t : I → ℚ) := ∑ i, max 0 (gross i - a i - t i)

def check [Fintype B] [Fintype J] (A : Finset I) (a t : I → ℚ) : Bool :=
  decide (Feasible block label cost fee a t ∧ dual gross a t = value block label gross cost fee A)

private theorem transfers (t : I → ℚ) (A : Finset I)
    (ht : ∀ j, (∑ i with label i = j, t i) = 0 ∧
      ∑ i with label i = j, max 0 (t i) ≤ fee j) :
    ∑ i ∈ A, t i ≤ expense label fee A := by
  have byBin : ∑ i ∈ A, t i = ∑ j ∈ splits label A, ∑ i ∈ A with label i = j, t i := by
    rw [← sum_fiberwise_of_maps_to (g := label) (t := A.image label)
      (fun _ h => mem_image_of_mem _ h) t]
    symm
    apply sum_subset inter_subset_left
    intro j used whole
    have full : A.filter (fun i => label i = j) = univ.filter (fun i => label i = j) := by
      refine Subset.antisymm (filter_subset_filter _ (subset_univ A)) ?_
      intro i hi
      obtain ⟨mem, eq⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨?_, eq⟩
      by_contra miss
      exact whole (mem_inter.mpr ⟨used, mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem, miss⟩, eq⟩⟩)
    rw [full]
    exact (ht j).1
  rw [byBin, expense]
  refine sum_le_sum fun j _ => le_trans ?_ (ht j).2
  exact (sum_le_sum fun i _ => le_max_right 0 (t i)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ A))
      fun _ _ _ => le_max_left _ _)

theorem weak_duality {a t : I → ℚ} (ok : Feasible block label cost fee a t) (A : Finset I) :
    value block label gross cost fee A ≤ dual gross a t := by
  have paid : ∑ i ∈ A, a i ≤ ∑ b ∈ A.image block, cost b := by
    rw [← sum_fiberwise_of_maps_to (g := block) (t := A.image block)
      (fun _ h => mem_image_of_mem _ h) a]
    exact sum_le_sum fun b _ =>
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ A))
        fun i _ _ => ok.1 i).trans (ok.2.1 b)
  have net : (∑ i ∈ A, gross i) - (∑ i ∈ A, a i) - (∑ i ∈ A, t i) ≤ dual gross a t := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, dual]
    exact (sum_le_sum fun i _ => le_max_right 0 (gross i - a i - t i)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => le_max_left _ _)
  unfold value
  linarith only [net, paid, transfers label fee t A ok.2.2]

/-- A matching allocation proves optimality over every subset of requests. -/
theorem check_sound [Fintype B] [Fintype J] (A : Finset I) (a t : I → ℚ)
    (ok : check block label gross cost fee A a t = true) :
    ∀ U, value block label gross cost fee U ≤ value block label gross cost fee A := by
  obtain ⟨feasible, eq⟩ := of_decide_eq_true ok
  exact fun U => (weak_duality block label gross cost fee feasible U).trans_eq eq

section Diagnostics

/-- The schedule Q is fixed by the cheap label, before seeing the reply.
The decoder gets no reply on bins outside Q. -/
def Implements {Y : Type} (A : Finset I) (Q : Finset J) (test : I → Y)
    (act : J → Option Y → Bool) : Prop :=
  ∀ i, act (label i) (if label i ∈ Q then some (test i) else none) = decide (i ∈ A)

omit [Fintype I] in
private theorem reject {Y : Type} {A : Finset I} {Q : Finset J} {test : I → Y}
    {act : J → Option Y → Bool} (ok : Implements label A Q test act)
    {j : J} (skip : j ∉ Q) {i : I} (eq : label i = j) :
    act j none = decide (i ∈ A) := by
  simpa only [eq, ite_eq_right skip] using ok i

theorem necessary {Y : Type} {A : Finset I} {Q : Finset J} {test : I → Y}
    {act : J → Option Y → Bool} (ok : Implements label A Q test act) :
    splits label A ⊆ Q := by
  intro j hj
  obtain ⟨yes, no⟩ := mem_inter.mp hj
  obtain ⟨i, hi, ei⟩ := mem_image.mp yes
  obtain ⟨k, hk, ek⟩ := mem_image.mp no
  by_contra skip
  have same := (reject label ok skip ei).symm.trans (reject label ok skip ek)
  simp [hi, (mem_sdiff.mp hk).2] at same

/-- A one-bit reply can attain the ceiling if it may encode the chosen
actions themselves. This is an offline construction on the given requests. -/
theorem realize (A : Finset I) :
    ∃ (test : I → Bool) (act : J → Option Bool → Bool),
      Implements label A (splits label A) test act := by
  refine ⟨fun i => decide (i ∈ A), fun j b => b.getD (decide (j ∈ A.image label)), ?_⟩
  intro i
  by_cases hit : label i ∈ splits label A
  · simp [hit]
  by_cases yes : i ∈ A
  · simp [hit, yes, mem_image_of_mem label yes]
  have absent : label i ∉ A.image label := fun seen =>
    hit (mem_inter.mpr ⟨seen, mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, yes⟩)⟩)
  simp [hit, absent, yes]

/-- Every implementable plan pays at least the split fees, including
when the paid test has more than two possible replies. -/
theorem implementation_le {Y : Type} {A : Finset I} {Q : Finset J} {test : I → Y}
    {act : J → Option Y → Bool} (hf : ∀ j, 0 ≤ fee j) (ok : Implements label A Q test act) :
    (∑ i ∈ A, gross i) - (∑ b ∈ A.image block, cost b) - (∑ j ∈ Q, fee j) ≤
      value block label gross cost fee A :=
  sub_le_sub_left (sum_le_sum_of_subset_of_nonneg (necessary label ok) fun j _ _ => hf j) _

/-- Zero split bins is exactly the restriction to triggers on cheap labels. -/
theorem unsplit_iff (A : Finset I) :
    splits label A = ∅ ↔ ∃ T : Finset J, A = univ.filter fun i => label i ∈ T := by
  constructor
  · intro no
    refine ⟨A.image label, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨mem_image_of_mem _, fun seen => ?_⟩
    by_contra miss
    have h : label i ∈ splits label A :=
      mem_inter.mpr ⟨seen, mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, miss⟩)⟩
    simp [no] at h
  · rintro ⟨T, rfl⟩
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨yes, no⟩ := mem_inter.mp hj
    obtain ⟨i, hi, ei⟩ := mem_image.mp yes
    obtain ⟨k, hk, ek⟩ := mem_image.mp no
    exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _, ek.trans ei.symm ▸ (mem_filter.mp hi).2⟩)

end Diagnostics

section Pricing

private theorem scaled (r : ℚ) (A : Finset I) :
    value block label gross cost (fun j => r * fee j) A =
      (∑ i ∈ A, gross i) - (∑ b ∈ A.image block, cost b) - r * expense label fee A := by
  simp only [value, expense, mul_sum]

variable {r s : ℚ} {C : Finset I}
    (flat : splits label C = ∅)
    (best : ∀ U, value block label gross cost (fun j => r * fee j) U ≤
      value block label gross cost (fun j => r * fee j) C)

include flat best

/-- Once a cheap trigger attains the ceiling, it stays optimal at every
higher price multiplier for nonnegative fees. -/
theorem above (hf : ∀ j, 0 ≤ fee j) (rs : r ≤ s) :
    ∀ U, value block label gross cost (fun j => s * fee j) U ≤
      value block label gross cost (fun j => s * fee j) C := by
  intro U
  have atR := best U
  have zero : expense label fee C = 0 := by simp [expense, flat]
  have pos : 0 ≤ expense label fee U := sum_nonneg fun j _ => hf j
  rw [scaled, scaled, zero] at atR ⊢
  linarith only [atR, mul_le_mul_of_nonneg_right rs pos]

/-- A tie incurring a positive split fee witnesses sharpness. At any
lower price that same selection beats every cheap trigger. -/
theorem below (A : Finset I) (pos : 0 < expense label fee A)
    (tie : value block label gross cost (fun j => r * fee j) A =
      value block label gross cost (fun j => r * fee j) C) (sr : s < r)
    (D : Finset I) (hd : splits label D = ∅) :
    value block label gross cost (fun j => s * fee j) D <
      value block label gross cost (fun j => s * fee j) A := by
  have atR := best D
  have zero : expense label fee D = 0 := by simp [expense, hd]
  have base : expense label fee C = 0 := by simp [expense, flat]
  rw [scaled, scaled, zero, base] at atR
  rw [scaled, scaled, base] at tie
  rw [scaled, scaled, zero]
  linarith only [atR, tie, mul_lt_mul_of_pos_right sr pos]

end Pricing

end Rati.Bridge.InspectionOracle
