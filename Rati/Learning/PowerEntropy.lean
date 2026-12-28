/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Approximating the entropy term by differences of powers

The uniform bound includes b = 0 and controls changing score cutoffs.
The factor 1 / (1 + p) is the p-th moment of a uniform coordinate.
-/

noncomputable section
namespace Rati.Learning
open Real Set

variable {p b : ℝ}

def powerDeficit (p b : ℝ) := b - b ^ (p + 1)

theorem entropy_max (hb : 0 ≤ b) : negMulLog b ≤ exp (-1) := by
  have hh := negMulLog_le_one_sub_self (mul_nonneg (exp_pos 1).le hb)
  rw [negMulLog_mul, negMulLog, log_exp] at hh
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  linarith only [hh]

theorem entropy_peak : negMulLog (exp (-1)) = exp (-1) := by
  rw [negMulLog, log_exp]
  ring

private theorem log_square_bound (hb : b ∈ Icc (0 : ℝ) 1) :
    b * (-log b) ^ 2 ≤ 4 := by
  have hn := negMulLog_nonneg (sqrt_nonneg b) (sqrt_le_one.mpr hb.2)
  have hh := (negMulLog_le_one_sub_self (sqrt_nonneg b)).trans (sub_le_self _ (sqrt_nonneg _))
  have hs := pow_le_pow_left₀ hn hh 2
  rw [negMulLog, log_sqrt hb.1, mul_pow, neg_sq, sq_sqrt hb.1] at hs
  linarith only [hs]

private theorem log_power_bound (hb : b ∈ Ioc (0 : ℝ) 1) (hp : 0 < p) :
    0 ≤ p * (-log b) - (1 - b ^ p) ∧
      p * (-log b) - (1 - b ^ p) ≤ (p * (-log b)) ^ 2 := by
  have hv := rpow_pos_of_pos hb.1 p
  have hh := log_le_sub_one_of_pos hv
  have hl := self_sub_one_le_mul_log hv.le
  rw [log_rpow hb.1] at hh hl
  have he : 0 ≤ p * (-log b) - (1 - b ^ p) := by linarith only [hh]
  exact ⟨he, by linarith only [mul_nonneg (mul_nonneg hp.le
    (neg_nonneg.mpr (log_nonpos hb.1.le hb.2))) he, hl]⟩

theorem power_entropy (hp : 0 < p) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ negMulLog b - powerDeficit p b / (p * (p + 1)) ∧
    negMulLog b - powerDeficit p b / (p * (p + 1)) ≤ 5 * p := by
  rcases hb.1.eq_or_lt with he | hl
  · simp [← he, powerDeficit, zero_rpow (add_pos hp zero_lt_one).ne', hp.le]
  have hb' : b ∈ Ioc (0 : ℝ) 1 := ⟨hl, hb.2⟩
  have hh := log_power_bound hb' hp
  have h₁ := mul_nonneg hl.le hh.1
  have h₂ := mul_le_mul_of_nonneg_left hh.2 hl.le
  have h₃ := mul_nonneg (sq_nonneg p) (negMulLog_nonneg hb.1 hb.2)
  have h₄ := mul_le_mul_of_nonneg_left ((negMulLog_le_one_sub_self hb.1).trans
    (sub_le_self _ hb.1)) (sq_nonneg p)
  have h₅ := mul_le_mul_of_nonneg_left (log_square_bound hb) (sq_nonneg p)
  simp only [negMulLog, powerDeficit, Real.rpow_add_one hl.ne'] at h₃ h₄ ⊢
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith only [h₁, h₃]
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [h₂, h₄, h₅, pow_pos hp 3]

end Rati.Learning
