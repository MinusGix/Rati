/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMovingTransfer

/-!
# Rescaling at capital records

Use the reciprocal of the highest previous capital, with an initial
record of one. A new record lowers the next stake. The capital set aside
at that reduction pays for the error from an unexpectedly large mark.
At least half remains as credit. If the total credit is bounded, a late
tail has little credit and the stake cannot fall by another factor of two.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Finset

variable {E F V U a : ℕ → ℚ} {B : ℚ}

private def peak (E : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => max (peak E n) (E n)

private theorem peak_mono (E : ℕ → ℚ) : Monotone (peak E) :=
  monotone_nat_of_le_succ fun _ => le_max_left ..

private theorem peak_pos (E : ℕ → ℚ) (n : ℕ) : 0 < peak E n :=
  lt_of_lt_of_le (show 0 < peak E 0 from one_pos) (peak_mono E (Nat.zero_le n))

/-- The stake on day `n` uses only marks strictly before day `n`. -/
def fraction (E : ℕ → ℚ) (n : ℕ) : ℚ := 1 / peak E n

theorem fraction_past (n : ℕ) (agree : ∀ i < n, E i = F i) :
    fraction E n = fraction F n := by
  have same : peak E n = peak F n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [peak, peak, ih (fun i hi => agree i (Nat.lt_succ_of_lt hi)), agree n (Nat.lt_succ_self n)]
  exact congrArg (1 / ·) same

theorem fraction_zero (E : ℕ → ℚ) : fraction E 0 = 1 := one_div_one

theorem fraction_pos (E : ℕ → ℚ) (i : ℕ) : 0 < fraction E i :=
  one_div_pos.mpr (peak_pos E i)

theorem fraction_anti (E : ℕ → ℚ) : Antitone (fraction E) :=
  fun i _ le => one_div_le_one_div_of_le (peak_pos E i) (peak_mono E le)

theorem fraction_mark (E : ℕ → ℚ) (i : ℕ) : fraction E (i + 1) * E i ≤ 1 := by
  rw [fraction, div_mul_eq_mul_div, one_mul, div_le_one (peak_pos E _)]
  exact le_max_right ..

theorem credit_nn (E : ℕ → ℚ) (nn : ∀ i, 0 ≤ E i) (i : ℕ) :
    0 ≤ (fraction E i - fraction E (i + 1)) * E i :=
  mul_nonneg (sub_nonneg.mpr (fraction_anti E (Nat.le_succ i))) (nn i)

/-- The stake changes only at a new record, when multiplying by the
new stake converts the credit exactly into the decrease in stake. -/
private theorem decrease (E : ℕ → ℚ) (i : ℕ) :
    (fraction E i - fraction E (i + 1)) * E i * fraction E (i + 1) =
      fraction E i - fraction E (i + 1) := by
  rcases le_total (E i) (peak E i) with old | fresh
  · simp only [fraction, peak, max_eq_left old, sub_self, zero_mul]
  have pos := (peak_pos E i).trans_le fresh
  rw [mul_assoc, fraction, fraction, peak, max_eq_right fresh, mul_one_div_cancel pos.ne', mul_one]

/-- Summable credit forces a strictly positive lower bound on all stakes. -/
theorem fraction_lower (nn : ∀ i, 0 ≤ E i)
    (paid : FiniteCost (fun i => (fraction E i - fraction E (i + 1)) * E i)) :
    ∃ c : ℚ, 0 < c ∧ ∀ i, c ≤ fraction E i := by
  obtain ⟨C, bound⟩ := paid.2
  obtain ⟨m, _, quiet⟩ := quiet_tail paid.1 bound 0 (show (0 : ℚ) < 1 / 2 by norm_num)
  have pos := fraction_pos E m
  refine ⟨fraction E m / 2, half_pos pos, fun n => ?_⟩
  rcases le_total n m with early | late
  · exact (half_lt_self pos).le.trans (fraction_anti E early)
  have total : fraction E m - fraction E n ≤ (1 / 2 : ℚ) * fraction E m := by
    have tel : (∑ i ∈ Ico m n, (fraction E i - fraction E (i + 1))) =
        fraction E m - fraction E n := by
      simpa only [neg_sub_neg] using sum_Ico_sub (fun i => -fraction E i) late
    rw [← tel]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (quiet m le_rfl n late) pos.le)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have le := Nat.le_succ_of_le (mem_Ico.mp hi).1
    exact (decrease E i).symm.trans_le
      (mul_le_mul_of_nonneg_left (fraction_anti E le) (credit_nn E nn i))
  linarith only [total]

/-- On the current mark the fee consumes at most a quarter of the
credit plus the ordinary fee on one unit. The previous mark is already
bounded at the stake used today. -/
private theorem daily (nn : ∀ i, 0 ≤ E i) (i : ℕ) {v p d : ℚ}
    (low : 3 / 4 * E i ≤ v) (small : 0 ≤ d ∧ d ≤ 1 / 8) (past : fraction E i * p ≤ B) :
    fraction E (i + 1) * v + 1 / 2 * ((fraction E i - fraction E (i + 1)) * E i) ≤
      fraction E i * (v - 2 * d * (E i + p)) + 2 * (1 + B) * d := by
  have saved := mul_le_mul_of_nonneg_left low
    (sub_nonneg.mpr (fraction_anti E (Nat.le_succ i)))
  have fee := mul_le_mul_of_nonneg_right small.2 (credit_nn E nn i)
  have now := mul_le_mul_of_nonneg_left (fraction_mark E i) small.1
  have before := mul_le_mul_of_nonneg_left past small.1
  linarith only [saved, fee, now, before]

/-- The reserve covers both the scaled mark and half the accumulated
credit. An opening balance of at least one covers the initial reference
capital as well as every later rescaled previous mark. -/
theorem account (nn : ∀ i, 0 ≤ E i) (n : ℕ) (low : ∀ i ≤ n, (3 / 4 : ℚ) * E i ≤ V i)
    (small : ∀ i, 0 ≤ a i ∧ a i ≤ 1 / 8) (start : 1 ≤ B)
    (step0 : fraction E 0 * (V 0 - B - 2 * a 0 * (E 0 + B)) ≤ U 0)
    (step : ∀ i, fraction E (i + 1) *
      (V (i + 1) - V i - 2 * a (i + 1) * (E (i + 1) + E i)) ≤ U (i + 1) - U i) :
    fraction E (n + 1) * V n +
      (1 / 2 : ℚ) * (∑ i ∈ range (n + 1), (fraction E i - fraction E (i + 1)) * E i) ≤
        U n + B + (2 * (1 + B)) * (∑ i ∈ range (n + 1), a i) := by
  induction n with
  | zero =>
    have first := daily nn 0 (low 0 le_rfl) (small 0)
      (show fraction E 0 * B ≤ B by rw [fraction_zero, one_mul])
    rw [fraction_zero] at step0 first
    rw [sum_range_one, sum_range_one, fraction_zero]
    linarith only [first, step0]
  | succ n ih =>
    have prev := ih fun i hi => low i (Nat.le_succ_of_le hi)
    have nextDay := daily nn (n + 1) (low _ le_rfl) (small (n + 1))
      ((fraction_mark E n).trans start)
    simp only [sum_range_succ _ (n + 1)]
    linarith only [prev, step n, nextDay]

end Rati.LogicalInduction.Universal.Effective.Spread
