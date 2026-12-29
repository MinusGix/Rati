/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OffsetDecay

/-! # A logarithmic remainder is negligible at every finite offset

Multiplying the inverse exposure by any fixed power of its
logarithm leaves an error below all the false-alarm scales.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology
variable {B J A w X : ℕ → ℝ} {v z k b K a s : ℝ}

theorem offset_below_power (hb : Tendsto B atTop atTop) (s : ℝ) :
    ∀ᶠ n in atTop, offsetWeight B s n ≤ B n ^ ((3 : ℝ) / 4) := by
  filter_upwards [hb.eventually (eventually_gt_atTop 1),
    (window_root_log.comp hb).eventually (eventually_ge_atTop (4 * s))] with n hn he
  simp only [Function.comp_apply] at he
  have ht := log_pos hn
  rw [offsetWeight, rpow_def_of_pos (zero_lt_one.trans hn), exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right he (sqrt_nonneg (log (B n))), sq_sqrt ht.le]

theorem offset_log_remainder (hb : Tendsto B atTop atTop) (s : ℝ) (d : ℕ) :
    Tendsto (fun n => offsetWeight B s n * (log (B n) ^ d / B n)) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (d : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp hb
  simp only [rpow_natCast] at ht
  have he := hb.eventually (eventually_gt_atTop 1)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [he] with n hn
    have := log_pos hn
    unfold offsetWeight
    positivity
  filter_upwards [he, offset_below_power hb s] with n hn hx
  have hp := zero_lt_one.trans hn
  have := log_pos hn
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ log (B n) ^ d / B n)).trans_eq ?_
  have hh : B n ^ ((3 : ℝ) / 4) * B n ^ ((1 : ℝ) / 4) = B n := by
    rw [← rpow_add hp, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, rpow_one]
  rw [Function.comp_apply, ← mul_div_assoc, div_eq_div_iff hp.ne' (by positivity)]
  linarith only [congrArg (fun x => x * log (B n) ^ d) hh]

theorem offset_moment_error (hb : Tendsto B atTop atTop) (hj : ∀ n, B n ≤ J n)
    (ha : ∀ᶠ n in atTop, A n ∈ Icc (1 : ℝ) (b * log (B n))) (hk : 0 ≤ K) (s : ℝ) :
    Tendsto (fun n => offsetWeight B s n * ((A n ^ 2 + A n ^ 6) * K / J n))
      atTop (𝓝 0) := by
  have ht := (offset_log_remainder hb s 6).const_mul (2 * b ^ 6 * K)
  rw [mul_zero] at ht
  have he := hb.eventually (eventually_gt_atTop 1)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [he] with n hn
    have := hn.trans_le (hj n)
    unfold offsetWeight
    positivity
  filter_upwards [he, ha] with n hn h
  have hv := zero_lt_one.trans hn
  have hh : A n ^ 2 + A n ^ 6 ≤ 2 * (b * log (B n)) ^ 6 := by
    linarith only [pow_le_pow_right₀ h.1 (by decide : 2 ≤ 6),
      pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 6]
  refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right hh hk) hv (hj n)) (exp_pos _).le).trans_eq ?_
  unfold offsetWeight
  ring

end Rati.SLT.Switch
