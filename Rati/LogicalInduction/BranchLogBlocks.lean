/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Counting dates with a given logarithmic preview

For a base b greater than one, the dates whose index plus one has floor
logarithm j form a block of exactly b^j(b-1) terms. The counting identity
works for any additive cost and keeps the starting day at zero.
-/

public section

namespace Rati.LogicalInduction.Branching.Preview

open Finset

theorem sum_log_blocks {A : Type*} [AddCommMonoid A] {b : ℕ} (hb : 2 ≤ b)
    (f : ℕ → A) (k : ℕ) :
    (∑ i ∈ range (b ^ k - 1), f (Nat.log b (i + 1))) =
      ∑ j ∈ range k, (b ^ j * (b - 1)) • f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos : 0 < b := by omega
    have nonzero : 0 < b ^ k := Nat.pow_pos pos
    have mono : b ^ k ≤ b ^ (k + 1) := Nat.pow_le_pow_right pos (Nat.le_succ k)
    let dates := Ico (b ^ k - 1) (b ^ (k + 1) - 1)
    have card : dates.card = b ^ k * (b - 1) := by
      unfold dates
      rw [Nat.card_Ico, Nat.mul_sub, Nat.mul_one, ← pow_succ]
      omega
    rw [← sum_range_add_sum_Ico _ (Nat.sub_le_sub_right mono 1), ih, sum_range_succ]
    refine congrArg (_ + ·) ?_
    rw [← card, ← sum_const]
    refine sum_congr rfl fun i hi => congrArg f ?_
    obtain ⟨lo, high⟩ := mem_Ico.mp hi
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

end Rati.LogicalInduction.Branching.Preview
