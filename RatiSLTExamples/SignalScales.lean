/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalDetection

/-!
# Variation of the information scales on doubling intervals

The quantities h, T and I used by the two-window estimator are
monotone within a block and change by at most fixed factors. The
squared error after extrapolation still vanishes with a log I loss.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter Set
open scoped Topology

variable {b : ℝ} {n m : ℕ}

theorem eventually_valid (hb : b ∈ Icc 0 (1 / 2)) : ∀ᶠ n : ℕ in atTop, Valid b n := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 16)] with n hn using ⟨hb.1, hb.2, hn⟩

namespace Valid

variable (h : Valid b n)
include h

theorem next (hn : n ≤ m) : Valid b m :=
  ⟨h.nonneg, h.subcritical, h.large.trans (Real.log_le_log h.np (by exact_mod_cast hn))⟩

theorem log_le_info : Real.log n ≤ 4 * info b n := by
  have he : load b n ≤ 4 * (n : ℝ) ^ (1 - 2 * b) := by
    rw [load, Real.rpow_def_of_pos h.np]
    linarith only [Real.add_one_le_exp (Real.log n * (1 - 2 * b)), mul_nonneg h.gap h.lp.le]
  rw [info, ← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right he h.wp.le, h.product]

theorem load_le_log : load b n ≤ 4 + Real.log (info b n) / 4 := by
  have he : 0 ≤ Real.log (width b n) := Real.log_nonneg (by linarith [h.two])
  rw [load, info, Real.log_mul (Real.rpow_pos_of_pos h.np _).ne' h.wp.ne', Real.log_rpow h.np]
  linarith

theorem log_double : Real.log (↑(2 * n) : ℝ) ≤ 2 * Real.log n := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) h.np.ne']
  linarith only [h.large, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem load_mono (hn : n ≤ m) : load b n ≤ load b m := by
  have he := Real.log_le_log h.np (by exact_mod_cast hn : (n : ℝ) ≤ m)
  unfold load
  linarith only [mul_le_mul_of_nonneg_left he h.gap]

theorem width_mono (hn : n ≤ m) : width b n ≤ width b m := by
  have he := Real.log_le_log h.np (by exact_mod_cast hn : (n : ℝ) ≤ m)
  rw [width, width, div_le_div_iff₀ h.hp (h.next hn).hp]
  unfold load
  linarith only [he]

theorem info_mono (hn : n ≤ m) : info b n ≤ info b m := by
  have hp := h.np
  exact mul_le_mul (Real.rpow_le_rpow hp.le (by exact_mod_cast hn) h.gap)
    (h.width_mono hn) h.wp.le (by positivity)

theorem width_double (hm : m ∈ Icc n (2 * n)) : width b m ≤ 2 * width b n := by
  have he := (Real.log_le_log (h.next hm.1).np (by exact_mod_cast hm.2)).trans h.log_double
  rw [width, width, ← mul_div_assoc]
  exact div_le_div₀ (by have := h.lp; positivity) he h.hp (h.load_mono hm.1)

theorem info_double (hm : m ∈ Icc n (2 * n)) : info b m ≤ 4 * info b n := by
  have he : (m : ℝ) ^ (1 - 2 * b) ≤ 2 * (n : ℝ) ^ (1 - 2 * b) := by
    have ht : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm.2
    refine (Real.rpow_le_rpow (by positivity) ht h.gap).trans ?_
    rw [Real.mul_rpow (by norm_num) h.np.le]
    have hs := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith [h.nonneg] : 1 - 2 * b ≤ 1)
    rw [Real.rpow_one] at hs
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  refine (mul_le_mul he (h.width_double hm) (h.next hm.1).wp.le (by positivity)).trans_eq ?_
  unfold info
  ring

end Valid

theorem info_atTop (hb : b ∈ Icc 0 (1 / 2)) : Tendsto (info b) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [eventually_valid hb] with n hn
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 4)).mpr hn.log_le_info

def lossScale (b : ℝ) (n : ℕ) := Real.log (info b n) / info b n

def rewardScale (b : ℝ) (n : ℕ) := (1 + load b n) ^ 2 * lossScale b n

def speedScale (b : ℝ) (n : ℕ) := lossScale b n / width b n ^ 2

theorem lossScale_zero (hb : b ∈ Icc 0 (1 / 2)) : Tendsto (lossScale b) atTop (𝓝 0) := by
  unfold lossScale
  simpa only [Function.comp_def, one_mul, add_zero, pow_one] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (info_atTop hb)

theorem rewardScale_zero (hb : b ∈ Icc 0 (1 / 2)) : Tendsto (rewardScale b) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.log (info b n) ^ 3 / info b n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp (info_atTop hb)
  have he : ∀ᶠ n in atTop, 0 ≤ rewardScale b n ∧
      rewardScale b n ≤ Real.log (info b n) ^ 3 / info b n := by
    filter_upwards [eventually_valid hb,
      (Real.tendsto_log_atTop.comp (info_atTop hb)).eventually (eventually_ge_atTop 8)]
      with n hn hl
    change 8 ≤ Real.log (info b n) at hl
    have hp : 0 ≤ lossScale b n := div_nonneg (by linarith) hn.ip.le
    exact ⟨mul_nonneg (sq_nonneg _) hp, (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hn.four] : 0 ≤ 1 + load b n)
        (show 1 + load b n ≤ Real.log (info b n) by linarith [hn.load_le_log]) 2)
      hp).trans_eq (by unfold lossScale; ring)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (he.mono fun _ hh => hh.1) (he.mono fun _ hh => hh.2)

theorem speedScale_zero (hb : b ∈ Icc 0 (1 / 2)) : Tendsto (speedScale b) atTop (𝓝 0) := by
  have he : ∀ᶠ n in atTop, 0 ≤ speedScale b n ∧ speedScale b n ≤ lossScale b n := by
    filter_upwards [eventually_valid hb] with n hn
    have hh : 1 ≤ info b n := by linarith only [hn.log_le_info, hn.large]
    have hp : 0 ≤ lossScale b n := div_nonneg (Real.log_nonneg hh) hn.ip.le
    exact ⟨div_nonneg hp (sq_nonneg _), div_le_self hp (one_le_pow₀ (by linarith [hn.two]))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lossScale_zero hb)
    (he.mono fun _ hh => hh.1) (he.mono fun _ hh => hh.2)

theorem Valid.loss_compare (h : Valid b n) (hm : m ∈ Icc n (2 * n)) :
    lossScale b n ≤ 4 * lossScale b m := by
  have hp := (h.next hm.1).ip
  have hl := Real.log_le_log h.ip (h.info_mono hm.1)
  have hs : 0 ≤ Real.log (info b n) := Real.log_nonneg (by linarith [h.log_le_info, h.large])
  rw [lossScale, lossScale, ← mul_div_assoc, div_le_div_iff₀ h.ip hp]
  linarith only [mul_le_mul_of_nonneg_right hl h.ip.le, mul_le_mul_of_nonneg_left
    (h.info_double hm) hs]

end Rati.SLT.DiscountProbe.Ages.SpeedBand
