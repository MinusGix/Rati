/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalLossBounds

/-!
# A maximal signal at the slowest allowed speed

The signal cannot get larger and the speed cannot decrease.
At the final age alone the two discrepancies now have the same
direction. This removes the extrapolation loss.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter Set
open scoped Topology

/-- Speed resolution at a maximal signal when only faster decay is allowed. -/
def cornerWidth (b : ℝ) (n : ℕ) := noise b n / Real.log n

variable {x b : ℝ} {n : ℕ} {w : ℝ × ℝ}

theorem noise_zero (hb : b ∈ Icc 0 (1 / 2)) :
    Tendsto (noise b) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rewardWidth_zero hb)
    ?_ ?_
  · filter_upwards [eventually_valid hb] with n h using h.noise_pos.le
  filter_upwards [eventually_valid hb] with n h using h.noise_reward

namespace Valid

variable (h : Valid b n)
include h

theorem corner_pos : 0 < cornerWidth b n := div_pos h.noise_pos h.lp

theorem corner_log : Real.log n * cornerWidth b n = noise b n :=
  mul_div_cancel₀ _ h.lp.ne'

theorem corner_noise : cornerWidth b n ≤ noise b n :=
  div_le_self h.noise_pos.le (by linarith only [h.two,h.width_short])

theorem corner_cube : noise b n ^ 3 ≤ 4 * cornerWidth b n := by
  rw [pow_succ,h.noise_sq, one_div, inv_mul_eq_div, cornerWidth,
    ← mul_div_assoc,div_le_div_iff₀ h.ip h.lp]
  linarith only [mul_le_mul_of_nonneg_left h.log_le_info h.noise_pos.le]

theorem one_way (hx : |x| = 1) (hw : |w.1| ≤ 1) (ha : b ≤ w.2)
    (he : error x b n w < 1 / 2) :
    |w.1 - x| ≤ 2 * error x b n w ∧
    Real.log n * (w.2 - b) ≤ 2 * error x b n w := by
  let D := Real.log n * (w.2 - b)
  let a := Real.exp (-D)
  have hd : 0 ≤ D := mul_nonneg h.lp.le (sub_nonneg.mpr ha)
  have hp : 0 < a := Real.exp_pos _
  have hu : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  have hz := abs_pos.mp (zero_lt_one.trans_eq hx.symm)
  have ht : |w.1 * a - x| ≤ error x b n w := by
    have h₁ : |terminal x b n w - 1| ≤ error x b n w := by
      have hh : error x b n w < 1 := by linarith
      unfold error deviation at hh ⊢
      rw [min_eq_right (lt_of_not_ge fun h' => hh.not_ge (le_min le_rfl h')).le]
      exact le_max_left _ _
    rwa [show terminal x b n w - 1 =
      (w.1 * Real.exp (Real.log n * (b-w.2)) - x) / x by rw [terminal, sub_div, div_self hz],
      abs_div,hx,div_one,
      show Real.log n * (b - w.2) = -D by unfold D; ring] at h₁
  have hh := abs_sub_abs_le_abs_sub x (w.1*a)
  rw [abs_mul,hx,abs_of_pos hp,abs_sub_comm] at hh
  have hl : 1 - a ≤ error x b n w := by
    linarith only [ht,hh,mul_le_of_le_one_left hp.le hw]
  constructor
  · refine (abs_sub_le w.1 (w.1*a) x).trans ?_
    rw [← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [ht,hl,mul_le_of_le_one_left (sub_nonneg.mpr hu) hw]
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp D) hp.le
  rw [show Real.exp D * a = 1 by unfold a; rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]]
    at h₁
  change D ≤ _
  linarith only [h₁,hl,mul_le_mul_of_nonneg_left
    (show 1/2 ≤ a by linarith only [he,hl]) hd]

end Valid

theorem cornerWidth_zero (hb : b ∈ Icc 0 (1 / 2)) :
    Tendsto (cornerWidth b) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_valid hb).mono fun _ h => h.corner_pos⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (noise_zero hb) ?_ ?_
  · filter_upwards [eventually_valid hb] with n h using h.corner_pos.le
  filter_upwards [eventually_valid hb] with n h using h.corner_noise

end Rati.SLT.DiscountProbe.Ages.SpeedBand
