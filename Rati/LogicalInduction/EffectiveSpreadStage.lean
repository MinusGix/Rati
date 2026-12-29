/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpread
import Rati.LogicalInduction.EffectiveMovingGateStep

/-!
# Sales and reserves for signed price differences

A shared decision announces either a purchase or a possible sale.
Both participants earn at least half the threshold on a purchase date.
A sale can cost at most the next installment of a geometric reserve.
Agreement is needed only about how to count earlier days.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Stage

open Finset
open Moving.Gate (limit_unit limit_anti)

variable {hit other : ℕ → ℕ → Bool} {d a : ℕ → ℚ}

/-- Whether a sale occurs can depend on the current stage and both orders. -/
def count (hit : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if hit n (count hit n) then count hit n + 1 else count hit n

theorem past (n : ℕ) (same : ∀ i < n, hit i = other i) : count hit n = count other n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count, ih (fun i hi => same i (Nat.lt_succ_of_lt hi)), same n (Nat.lt_succ_self n)]

structure Plays (hit : ℕ → ℕ → Bool) (d a : ℕ → ℚ) : Prop where
  bounds : ∀ n, -((count hit n : ℚ) + 1) ≤ a n ∧ a n ≤ 1
  sale : ∀ n, hit n (count hit n) → d n ≤ Signal.limit (count hit n)
  buy : ∀ n, ¬ hit n (count hit n) → Signal.limit (count hit n) / 2 ≤ d n ∧ a n = 1
  neg : ∀ n, d n < 0 → a n ≤ 0

private theorem sale_bound (h : Plays hit d a) (n : ℕ) (sale : hit n (count hit n)) :
    -((1 / 2 : ℚ) ^ (count hit n + 1)) ≤ a n * d n := by
  rcases lt_or_ge (d n) 0 with neg | nn
  · exact (neg_nonpos.mpr (by positivity)).trans
      (mul_nonneg_of_nonpos_of_nonpos (h.neg n neg) neg.le)
  have cap := (le_div_iff₀' (by positivity : 0 < (count hit n : ℚ) + 1)).mp (h.sale n sale)
  linarith only [cap, mul_le_mul_of_nonneg_right (h.bounds n).1 nn]

/-- Keep the unspent reserve and charge a common rate for every
date on which the stage stayed fixed. -/
private theorem progress (h : Plays hit d a) {q : ℚ}
    (rate : ∀ i, q ≤ Signal.limit (count hit i) / 2)
    (n : ℕ) : (1 / 2 : ℚ) ^ count hit n + ((n : ℚ) - count hit n) * q ≤
      1 + ∑ i ∈ range n, a i * d i := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [sum_range_succ, count, Nat.cast_succ]
    split
    · next sale =>
      have fee := sale_bound h n sale
      rw [pow_succ] at fee
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, fee]
    next high =>
      obtain ⟨le, eq⟩ := h.buy n high
      rw [eq, one_mul]
      linarith only [ih, (rate n).trans le]

theorem Plays.reserve (h : Plays hit d a) (n : ℕ) :
    -1 ≤ ∑ i ∈ range n, a i * d i := by
  have total := progress h (fun _ => (half_pos (limit_unit _).1).le) n
  have unused : 0 ≤ (1 / 2 : ℚ) ^ count hit n := by positivity
  linarith only [total, unused]

/-- With at most `k` stage changes, all but at most `k` dates earn
at least the positive half-threshold at stage `k`. -/
theorem Plays.rise (h : Plays hit d a) {k : ℕ} (cap : ∀ n, count hit n ≤ k) (M : ℚ) :
    ∃ n, M < ∑ i ∈ range (n + 1), a i * d i := by
  have pos := half_pos (limit_unit k).1
  obtain ⟨n, high⟩ := exists_nat_gt ((M + 1) / (Signal.limit k / 2) + k)
  have gain := (div_lt_iff₀ pos).mp (lt_sub_iff_add_lt.mpr high)
  have few := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr (cap (n + 1))) pos.le
  have total := progress h
    (fun i => div_le_div_of_nonneg_right (limit_anti (cap i)) (by norm_num)) (n + 1)
  have unused : 0 ≤ (1 / 2 : ℚ) ^ count hit (n + 1) := by positivity
  rw [Nat.cast_succ] at total
  exact ⟨n, by linarith only [gain, few, total, unused, pos]⟩

theorem large {k : ℕ} (reach : ∃ n, k < count hit n) :
    ∃ n, k ≤ count hit n ∧ hit n (count hit n) := by
  obtain ⟨n, high⟩ := reach
  induction n with
  | zero => simp [count] at high
  | succ n ih =>
    rw [count] at high
    split at high
    · next sale => exact ⟨n, Nat.le_of_lt_succ high, sale⟩
    exact ih high

end Rati.LogicalInduction.Universal.Effective.Spread.Stage
