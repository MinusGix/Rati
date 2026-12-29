/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Exact weighted selection from a finite range

Keep only whole blocks of tickets. For a uniform word in the range,
each block contributes exactly the prescribed number of tickets to
each index. The counts also cover zero weights and a range too small
to contain even one block, in which case no word is accepted.
-/

public section

namespace Rati.Bridge.ActivationDraw

/-- Index of the cumulative interval containing the ticket, starting
at zero. A ticket past the last interval returns the list length. -/
@[expose] def select (weights : List Nat) (ticket : Nat) : Nat :=
  match weights with
  | [] => 0
  | w :: ws => if ticket < w then 0 else (select ws (ticket - w)).succ

/-- Reject the final incomplete block and any word outside the range.
If the total weight is zero, the cutoff is zero and every word rejects. -/
@[expose] def draw (weights : List Nat) (range candidate : Nat) : Option Nat :=
  let total := weights.sum
  if candidate < (range / total) * total then some (select weights (candidate % total))
  else none

theorem select_lt (weights : List Nat) (ticket : Nat) (h : ticket < weights.sum) :
    select weights ticket < weights.length := by
  induction weights generalizing ticket with
  | nil => simp at h
  | cons w ws ih =>
    rw [select, List.length_cons]
    split
    · exact Nat.zero_lt_succ _
    · rw [List.sum_cons] at h
      exact Nat.succ_lt_succ (ih _ (by omega))

theorem draw_eq_some_iff (weights : List Nat) (range candidate i : Nat) :
    draw weights range candidate = some i ↔
      candidate < (range / weights.sum) * weights.sum ∧
        select weights (candidate % weights.sum) = i := by
  by_cases h : candidate < (range / weights.sum) * weights.sum <;> simp [draw, h]

/-- A successful draw always names an index in the list. -/
theorem draw_lt (weights : List Nat) (range candidate i : Nat)
    (h : draw weights range candidate = some i) : i < weights.length := by
  obtain ⟨ok, rfl⟩ := (draw_eq_some_iff _ _ _ _).mp h
  have pos : 0 < weights.sum := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ok
  exact select_lt weights _ (Nat.mod_lt _ pos)

/-- Size of the accepted part of the original word range. -/
theorem accepted_count (weights : List Nat) (range : Nat) :
    ((Finset.range range).filter fun x => (draw weights range x).isSome).card =
      (range / weights.sum) * weights.sum := by
  have eq : ((Finset.range range).filter fun x => (draw weights range x).isSome) =
      Finset.range ((range / weights.sum) * weights.sum) := by
    ext x
    by_cases h : x < (range / weights.sum) * weights.sum
    · simp [draw, h, h.trans_le (Nat.div_mul_le_self _ _)]
    · simp [draw, h]
  rw [eq, Finset.card_range]

private theorem select_shift (w : Nat) (ws : List Nat) (x : Nat) :
    select (w :: ws) (w + x) = (select ws x).succ := by
  simp [select, Nat.not_lt.mpr (Nat.le_add_right w x)]

/-- Within one block, the interval width at each index equals its weight. -/
theorem select_count (weights : List Nat) (i : Nat) (hi : i < weights.length) :
    ((Finset.range weights.sum).filter fun x => select weights x = i).card = weights[i] := by
  rw [Finset.card_filter]
  induction weights generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    have first : (∑ x ∈ Finset.range w, if select (w :: ws) x = i then 1 else 0) =
        ∑ _x ∈ Finset.range w, if 0 = i then 1 else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [select, ite_eq_left (Finset.mem_range.mp hx)]
    rw [List.sum_cons, Finset.sum_range_add, first]
    cases i with
    | zero => simp [select_shift]
    | succ i => simp [select_shift, ih i (Nat.lt_of_succ_lt_succ hi)]

private theorem repeat_sum (f : Nat → Nat) (q n : Nat) :
    (∑ x ∈ Finset.range (q * n), f (x % n)) = q * ∑ x ∈ Finset.range n, f x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Finset.sum_range_add, ih]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun x hx =>
      congrArg f (Nat.mul_add_mod_of_lt (Finset.mem_range.mp hx)))

/-- Exact raw-word count for each index. If any words are accepted, the
conditional frequencies are proportional to the original weights. -/
theorem draw_count (weights : List Nat) (range i : Nat) (hi : i < weights.length) :
    ((Finset.range range).filter fun x => draw weights range x = some i).card =
      (range / weights.sum) * weights[i] := by
  have eq : ((Finset.range range).filter fun x => draw weights range x = some i) =
      (Finset.range ((range / weights.sum) * weights.sum)).filter
        (fun x => select weights (x % weights.sum) = i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, draw_eq_some_iff]
    exact and_iff_right_of_imp fun h => h.1.trans_le (Nat.div_mul_le_self _ _)
  rw [eq, ← select_count weights i hi, Finset.card_filter, Finset.card_filter]
  exact repeat_sum (fun x => if select weights x = i then 1 else 0) _ _

/-- The conditional law without division. Its probability interpretation
requires a nonzero accepted count and a uniform source of words. -/
theorem exact_ratio (weights : List Nat) (range i : Nat) (hi : i < weights.length) :
    ((Finset.range range).filter fun x => draw weights range x = some i).card * weights.sum =
      ((Finset.range range).filter fun x => (draw weights range x).isSome).card * weights[i] := by
  rw [draw_count weights range i hi, accepted_count, Nat.mul_right_comm]

end Rati.Bridge.ActivationDraw
