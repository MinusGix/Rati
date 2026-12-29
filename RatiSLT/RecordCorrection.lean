/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ContaminationFisher

/-! # The second-order gain in information from a strong record

The gap between contamination information and its linear
approximation is at least the square of the record exposure.
For bounded exposures this order is exact.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}

theorem reflected_base_lower (d : ℝ) :
    1 + 4 * d ^ 2 + (d ^ 2) ^ 2 ≤ 1 + 4 * sinh d ^ 2 := by
  have hl := recordFisher_lower 1 (d / 2)
  rw [recordFisher_eq, info, Nat.cast_one, pow_one] at hl
  have h : d ^ 2 ≤ 4 * sinh (d / 2) ^ 2 := by linarith only [hl]
  have h' := mul_self_le_mul_self (sq_nonneg _) h
  have he : sinh d = 2 * sinh (d / 2) * cosh (d / 2) := by
    rw [← sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [he, mul_pow, cosh_sq]
  linarith only [h, h']

theorem recordFisher_gain (m : ℕ) (d : ℝ) :
    4 * info m d + (info m d) ^ 2 ≤ recordFisher m d := by
  rw [recordFisher_eq, le_sub_iff_add_le, add_comm _ (1 : ℝ), ← add_assoc]
  induction m with
  | zero => norm_num [info]
  | succ m ih =>
    have hn : 0 ≤ info m d := by unfold info; positivity
    have he : info (m + 1) d = info m d + d ^ 2 := by simp [info, add_mul]
    rw [he, pow_succ (1 + 4 * sinh d ^ 2) m]
    refine le_trans ?_ (mul_le_mul ih (reflected_base_lower d)
      (by positivity) (pow_nonneg (by positivity) m))
    let z := info m d
    change 1 + 4 * (z + d ^ 2) + (z + d ^ 2) ^ 2 ≤
      (1 + 4 * z + z ^ 2) * (1 + 4 * d ^ 2 + (d ^ 2) ^ 2)
    have hz : 0 ≤ z := hn
    linarith only [show 0 ≤ z * d ^ 2 * (14 + 4 * d ^ 2 + 4 * z + z * d ^ 2) by positivity]

theorem recordFisher_correction (hi : info m d ≤ L) :
    recordFisher m d - 4 * info m d ∈
      Icc (info m d ^ 2) (16 * exp (4 * L) * info m d ^ 2) := by
  have h₁ : 0 ≤ 4 * info m d := by unfold info; positivity
  have h₂ := exp_excess_le (le_refl (4 * info m d)) h₁
  have h₃ := exp_excess_le (mul_le_mul_of_nonneg_left hi
    (by norm_num : (0 : ℝ) ≤ 4)) h₁
  constructor
  · linarith only [recordFisher_gain m d]
  linarith only [recordFisher_upper m d, h₂, mul_le_mul_of_nonneg_right h₃ h₁]

end Rati.SLT.DiscountProbe.FreshPanel
