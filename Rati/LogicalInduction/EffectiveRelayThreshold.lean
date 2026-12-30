/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelay

/-!
# Increasing thresholds inside one block

Allow at most a geometric installment in losses throughout the block.
Within that allowance grow the thresholds fast enough that a final
purchase covers all earlier costs. A restart can then use the same
allowance again at the same stage.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

def fee (k : ℕ) : ℚ := (1 / 2 : ℚ) ^ (k + 2)

def ratio (k : ℕ) := 128 * stake k

/-- The first threshold is positive and depends on k alone. -/
def level (k i : ℕ) := fee k / (4 * stake k) / ratio k ^ (length k - i - 1)

theorem length_pos (k : ℕ) : 0 < length k := by
  unfold length
  positivity

theorem length_mono : Monotone length := by
  intro i j le
  unfold length
  gcongr

theorem full_lot (k : ℕ) : length k * lot k = stake k := by
  have pos := stake_pos k
  simp only [length, lot, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  change 512 * (stake k) ^ 2 * (1 / (512 * stake k)) = stake k
  field_simp

theorem fee_pos (k : ℕ) : 0 < fee k := by
  unfold fee
  positivity

theorem fee_le (k : ℕ) : fee k ≤ 1 / 4 := by
  rw [fee, pow_add]
  linarith only [pow_le_one₀ (n := k) (by norm_num : (0 : ℚ) ≤ 1/2) (by norm_num)]

theorem large_ratio (k : ℕ) : 128 ≤ ratio k := by
  unfold ratio
  linarith only [one_le_stake k]

theorem level_pos (k i : ℕ) : 0 < level k i := by
  have sp := stake_pos k
  have fp := fee_pos k
  have rp : 0 < ratio k := lt_of_lt_of_le (by norm_num) (large_ratio k)
  unfold level
  positivity

theorem level_le (k i : ℕ) : 4 * stake k * level k i ≤ fee k := by
  have one : 1 ≤ ratio k := le_trans (by norm_num) (large_ratio k)
  have sp : 0 < 4 * stake k := mul_pos (by norm_num) (stake_pos k)
  rw [mul_comm, ← le_div_iff₀ sp]
  exact div_le_self (div_pos (fee_pos k) sp).le (one_le_pow₀ one)

variable {k i : ℕ}

theorem level_next (lt : i + 1 < length k) :
    level k (i + 1) = ratio k * level k i := by
  have pos := lt_of_lt_of_le (by norm_num : (0 : ℚ) < 128) (large_ratio k)
  rw [level, level, show length k - i - 1 = (length k - (i + 1) - 1) + 1 by omega, pow_succ]
  field_simp

/-- Earlier dates in this block together cost at most a sixteenth of
today's threshold, for either account. -/
theorem prior_cost (lt : i < length k) :
    ∑ j ∈ range i, 2 * stake k * level k j ≤ level k i / 16 := by
  induction i with
  | zero => simpa using div_nonneg (level_pos k 0).le (by norm_num : (0 : ℚ) ≤ 16)
  | succ i ih =>
    have bound := ih (Nat.lt_of_succ_lt lt)
    rw [sum_range_succ, level_next lt, ratio]
    linarith only [bound, level_pos k i, mul_le_mul_of_nonneg_right (one_le_stake k)
      (level_pos k i).le]

theorem total_cost (lt : i < length k) :
    ∑ j ∈ range (i + 1), 2 * stake k * level k j ≤ fee k := by
  rw [sum_range_succ]
  linarith only [prior_cost lt, level_le k i, level_pos k i,
    mul_le_mul_of_nonneg_right (one_le_stake k) (level_pos k i).le]

end Rati.LogicalInduction.Universal.Effective.Corner.Relay
