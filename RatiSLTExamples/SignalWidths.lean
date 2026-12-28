/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalVolumes
import RatiSLTExamples.BandTest
import RatiSLTExamples.SignalRates
import RatiSLTExamples.SpeedPair

/-!
# Statistical widths at a fixed nonzero signal

Noise measures error in the terminal rescaled signal. Speed uncertainty
propagates back to a wider interval for the original signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory BinaryEvidence Set Filter
open scoped Topology

def rewardWidth (b : ℝ) (n : ℕ) := load b n * noise b n

def speedWidth (b : ℝ) (n : ℕ) := noise b n / width b n

variable {b x : ℝ} {n : ℕ}

namespace Valid

variable (h : Valid b n)
include h

theorem reward_pos : 0 < rewardWidth b n := mul_pos h.hp h.noise_pos

theorem speed_pos : 0 < speedWidth b n := div_pos h.noise_pos h.wp

theorem speed_mul : speedWidth b n * width b n = noise b n :=
  div_mul_cancel₀ _ h.wp.ne'

theorem speed_log : Real.log n * speedWidth b n = rewardWidth b n := by
  rw [← h.product, speedWidth, rewardWidth]
  have := h.wp
  field_simp

theorem speed_noise : speedWidth b n ≤ noise b n :=
  div_le_self h.noise_pos.le (by linarith only [h.two])

theorem noise_reward : noise b n ≤ rewardWidth b n :=
  le_mul_of_one_le_left h.noise_pos.le (by linarith only [h.four])

theorem noise_small : noise b n ≤ 1 := by
  rw [noise, div_le_one (Real.sqrt_pos.mpr h.ip)]
  exact Real.le_sqrt_of_sq_le (by linarith only [h.two,h.width_le_info])

theorem speed_cube : noise b n ^ 3 ≤ speedWidth b n := by
  rw [pow_succ,h.noise_sq, one_div, inv_mul_eq_div, speedWidth]
  exact div_le_div_of_nonneg_left h.noise_pos.le h.wp h.width_le_info

theorem detection {W : Type*} [MeasurableSpace W] {μ : Measure W} {f α : W → ℝ}
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hf : Measurable f) (ha : Measurable α)
    (hu : ∀ᵐ w ∂μ, |f w| ≤ 1 ∧ 0 ≤ α w) :
    Detection μ (path x b) (sequence f α) (pair b n) (10 * info b n)
      (fun w => level x b n (f w, α w)) := by
  have hi := h.ip
  refine ⟨sequence_measurable hf ha,by positivity,h.pair_upper,?_,?_,
    fun w => h.level_nonneg _ _, coefficient x * info b n, ?_⟩
  · exact hu.mono fun w hw => h.detect (w := (f w, α w)) hx hx' hw.1 hw.2
  · exact measurable_const.mul ((measurable_error hf ha x b n).pow_const 2)
  intro w
  exact mul_le_of_le_one_right (mul_pos (coefficient_pos hx') hi).le
    (pow_le_one₀ (error_mem _ _ _ _).1 (error_mem _ _ _ _).2)

end Valid

theorem load_reward_zero (hb : b ∈ Icc 0 (1 / 2)) :
    Tendsto (fun n => load b n * rewardWidth b n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.log (info b n) ^ 4 / info b n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp (info_atTop hb)
  have he := ht.sqrt
  rw [Real.sqrt_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_valid hb] with n hn using (mul_pos hn.hp hn.reward_pos).le
  filter_upwards [eventually_valid hb,
    (Real.tendsto_log_atTop.comp (info_atTop hb)).eventually (eventually_ge_atTop 8)] with n hn hl
  change 8 ≤ Real.log (info b n) at hl
  apply Real.le_sqrt_of_sq_le
  rw [rewardWidth, ← mul_assoc, ← sq, mul_pow, hn.noise_sq, mul_one_div, ← pow_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn.hp.le
    (by linarith only [hn.load_le_log,hl]) _) hn.ip.le

theorem rewardWidth_zero (hb : b ∈ Icc 0 (1 / 2)) :
    Tendsto (rewardWidth b) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (load_reward_zero hb) ?_ ?_
  · filter_upwards [eventually_valid hb] with n hn using hn.reward_pos.le
  filter_upwards [eventually_valid hb] with n hn using
    le_mul_of_one_le_left hn.reward_pos.le (by linarith only [hn.four])

theorem speedWidth_zero (hb : b ∈ Icc 0 (1 / 2)) :
    Tendsto (speedWidth b) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_valid hb).mono fun _ hn => hn.speed_pos⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rewardWidth_zero hb) ?_ ?_
  · filter_upwards [eventually_valid hb] with n hn using hn.speed_pos.le
  filter_upwards [eventually_valid hb] with n hn using hn.speed_noise.trans hn.noise_reward

end Rati.SLT.DiscountProbe.Ages.SpeedBand
