/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalStrip
import RatiSLTExamples.HistoryInformation

/-!
# Bounded experiment distance on the displaced strip
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open BinaryEvidence BinaryRegression Set

variable {b x y α : ℝ} {n : ℕ} {U : Type*} {f : U → ℝ}

theorem add_distance (p q r : Fin n → ℝ) :
    strength (p-r) ≤ 2 * strength (p-q) + 2 * strength (q-r) := by
  simp only [strength,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  linarith only [sq_nonneg (p i + r i - 2 * q i)]

theorem same_speed_distance (n : ℕ) (x y α : ℝ) :
    strength (predictor n (y,α) - predictor n (x,α)) =
      endpointStrength α n * (y - x) ^ 2 := by
  simp only [strength,endpointStrength,cumulative,predictor,Pi.sub_apply,← mul_sub,
    mul_pow, Finset.sum_mul]

namespace Valid

variable (h : Valid b n)
include h

theorem center_distance (hx : |x| ≤ 1) (hα : α ∈ speedSlice b n) :
    strength (predictor n (center x b n α,α) - predictor n (x,b)) ≤ 1440 := by
  obtain ⟨hl,hu⟩ := slice_gap hα
  have hd := h.speed_pos.le.trans hl
  have he := scaled_distance x b n hd
  rw [sub_sub_cancel] at he
  have hg : |x * (b-α)| ≤ 2 * speedWidth b n := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_of_le_one_left hd hx).trans hu
  refine he.trans ((mul_le_mul h.spread_bound (sq_le_sq.mpr (hg.trans (le_abs_self _)))
    (sq_nonneg _) (by have := h.ip; positivity)).trans_eq ?_)
  rw [speedWidth, mul_pow, div_pow, h.noise_sq]
  have := h.wp
  have := h.ip
  field_simp
  ring

theorem nearby_strength (hα : α ∈ speedSlice b n) (hs : 2 * rewardWidth b n ≤ 1) :
    endpointStrength α n ≤ Real.exp 1 ^ 2 * (10 * info b n) := by
  have hd := h.speed_pos.le.trans (slice_gap hα).1
  refine le_trans (b := Real.exp 1 ^ 2 * endpointStrength b n) ?_
    (mul_le_mul_of_nonneg_left h.info_upper (sq_nonneg _))
  rw [endpointStrength,endpointStrength,strength,strength,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cumulative, decay_factor α b, mul_pow]
  have he : (↑(i.val+1) : ℝ) ^ (b-α) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by positivity) (show (↑(i.val + 1) : ℝ) ≤ n by exact_mod_cast i.isLt))
      hd) ((h.slice_shift hα).2.trans hs)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _)

theorem slice_distance (hx : |x| ≤ 1) (hα : α ∈ speedSlice b n)
    (hs : 2 * rewardWidth b n ≤ 1) (hy : |y - center x b n α| ≤ thickness x b n) :
    strength (predictor n (y,α) - predictor n (center x b n α,α)) ≤
      Real.exp 1 ^ 2 * 10 := by
  rw [same_speed_distance]
  refine (mul_le_mul (h.nearby_strength hα hs)
    (sq_le_sq.mpr ((hy.trans (h.thickness_small hx)).trans (le_abs_self _)))
    (sq_nonneg _) (by have := h.ip; positivity)).trans_eq ?_
  rw [h.noise_sq]
  have := h.ip
  field_simp

theorem strip_distance (hx : |x| ≤ 1) (hs : 2 * rewardWidth b n ≤ 1)
    {w : U × ℝ} (hw : w ∈ strip f x b n) :
    distanceSq (path x b) (curve f) n w ≤ 2 * (Real.exp 1 ^ 2 * 10) + 2 * 1440 := by
  refine (add_distance (predictor n (f w.1,w.2))
    (predictor n (center x b n w.2,w.2)) (predictor n (x,b))).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (h.slice_distance hx hw.1 hs hw.2) (by norm_num))
    (mul_le_mul_of_nonneg_left (h.center_distance hx hw.1) (by norm_num))

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
