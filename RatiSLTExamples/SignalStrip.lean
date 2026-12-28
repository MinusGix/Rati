/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalWidths

/-!
# A strip of plausible alternatives that displace both coordinates

A speed slightly below b allows a smaller original signal to match
the terminal predictor. The whole strip has bounded distance in the
experiment while both coordinates incur their natural losses.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open BinaryEvidence MeasureTheory Set Filter

def speedSlice (b : ℝ) (n : ℕ) := Icc (b - 2 * speedWidth b n) (b - speedWidth b n)

def center (x b : ℝ) (n : ℕ) (α : ℝ) := x * Real.exp (-(Real.log n * (b-α)))

def thickness (x b : ℝ) (n : ℕ) := |x| / 4 * noise b n

def strip {U : Type*} (f : U → ℝ) (x b : ℝ) (n : ℕ) :=
  {w : U × ℝ | w.2 ∈ speedSlice b n ∧ |f w.1 - center x b n w.2| ≤ thickness x b n}

variable {b x y α : ℝ} {n : ℕ} {U : Type*} {f : U → ℝ}

theorem measurable_strip [MeasurableSpace U] (hf : Measurable f) (x b : ℝ) (n : ℕ) :
    MeasurableSet (strip f x b n) := by
  change MeasurableSet ((Prod.snd ⁻¹' speedSlice b n) ∩
    {w : U × ℝ | |f w.1 - center x b n w.2| ≤ thickness x b n})
  exact (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (by unfold center; fun_prop) measurable_const)

namespace Valid

variable (h : Valid b n)
include h

theorem thickness_pos (hx : x ≠ 0) : 0 < thickness x b n :=
  mul_pos (div_pos (abs_pos.mpr hx) (by norm_num)) h.noise_pos

theorem thickness_small (hx : |x| ≤ 1) : thickness x b n ≤ noise b n :=
  mul_le_of_le_one_left h.noise_pos.le (by linarith)

omit h in
theorem slice_gap (hα : α ∈ speedSlice b n) :
    speedWidth b n ≤ b - α ∧ b - α ≤ 2 * speedWidth b n := by
  exact ⟨by linarith only [hα.2], by linarith only [hα.1]⟩

theorem slice_shift (hα : α ∈ speedSlice b n) :
    rewardWidth b n ≤ Real.log n * (b - α) ∧
    Real.log n * (b - α) ≤ 2 * rewardWidth b n := by
  obtain ⟨hl,hu⟩ := slice_gap hα
  rw [← h.speed_log, mul_left_comm (2 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hl h.lp.le,mul_le_mul_of_nonneg_left hu h.lp.le⟩

theorem center_shift (hα : α ∈ speedSlice b n) (hs : 2 * rewardWidth b n ≤ 1) :
    |x| / 2 * rewardWidth b n ≤ |x| - |center x b n α| := by
  obtain ⟨hl,hu⟩ := h.slice_shift hα
  rw [center,abs_mul,abs_of_pos (Real.exp_pos _),← mul_one_sub]
  have he := exp_loss (h.reward_pos.le.trans hl) (hu.trans hs)
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg x),
    mul_le_mul_of_nonneg_left hl (abs_nonneg x)]

theorem strip_losses {w : U × ℝ} (hw : w ∈ strip f x b n)
    (hs : 2 * rewardWidth b n ≤ 1) :
    (|x|/4)^2 * rewardWidth b n ^ 2 ≤ signalLoss (fun z : U × ℝ => f z.1) x w ∧
    speedWidth b n ^ 2 ≤ speedLoss Prod.snd b w := by
  have he : |x| / 4 * rewardWidth b n ≤ |f w.1 - x| := by
    have ht := (abs_sub_abs_le_abs_sub (f w.1) _).trans hw.2
    have hm := abs_sub_abs_le_abs_sub x (f w.1)
    rw [abs_sub_comm x] at hm
    unfold thickness at ht
    linarith only [ht, hm, h.center_shift (x := x) hw.1 hs,
      mul_le_mul_of_nonneg_left h.noise_reward (abs_nonneg x)]
  constructor
  · rw [signalLoss,← mul_pow,← sq_abs (f w.1 - x)]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) h.reward_pos.le) he 2
  rw [speedLoss, sub_sq_comm]
  exact le_min (pow_le_one₀ h.speed_pos.le (h.speed_noise.trans h.noise_small))
    (pow_le_pow_left₀ h.speed_pos.le (slice_gap hw.1).1 2)

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
