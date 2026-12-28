/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RobustEstimate
import RatiSLTExamples.BandFit

/-!
# A reward estimator for every speed interval

When the interval is short, fit the lower endpoint as if it were
known. Its larger predictor magnitudes ensure that the discrepancy
is at most log n times the width of the band, in relative terms.
On longer intervals use two weighted counts.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Set

variable {a b : ℝ} {n : ℕ} {w : ℝ × ℝ}

def uncertainty (a b : ℝ) (n : ℕ) := (b - a) * Real.log n

def rate (a b : ℝ) (n : ℕ) :=
  1 / info b n + min (uncertainty a b n ^ 2) (load b n ^ 2 / info b n)

def rule (a b : ℝ) (n : ℕ) :=
  if uncertainty a b n ^ 2 ≤ load b n ^ 2 / info b n then
    estimate (cumulative (decay a) n) else fit b n

def upperConst := max (4 / curvature ^ 2 * (2 * Real.exp 12)) (20 / separationConst ^ 2)

theorem upperConst_pos : 0 < upperConst := lt_max_of_lt_left (by
  have := curvature_pos
  positivity)

theorem relative_gap (hw : w ∈ band a b) (i : Fin n) :
    |predictor n w i - cumulative (decay a) n i * w.1| ≤
      |cumulative (decay a) n i| * uncertainty a b n := by
  let t := (↑(i.val + 1) : ℝ)
  have hp : 0 < t := by unfold t; positivity
  have ht : 1 ≤ t := by unfold t; norm_cast; omega
  have hn : t ≤ n := by unfold t; exact_mod_cast i.isLt
  have he : |t ^ (a - w.2) - 1| ≤ uncertainty a b n := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos ht
      (sub_nonpos.mpr hw.2.1))), Real.rpow_def_of_pos hp, uncertainty]
    linarith only [Real.add_one_le_exp (Real.log t * (a - w.2)),
      mul_le_mul (show w.2 - a ≤ b - a by linarith [hw.2.2]) (Real.log_le_log hp hn)
        (Real.log_nonneg ht) (by linarith [hw.2.1, hw.2.2])]
  rw [predictor_at a, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← sub_one_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hw.1)).trans he

theorem endpoint_anti (hab : a ≤ b) : endpointStrength b n ≤ endpointStrength a n := by
  unfold endpointStrength strength cumulative decay
  refine Finset.sum_le_sum fun i _ => ?_
  refine pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le ?_ (neg_le_neg hab)) 2
  norm_cast
  omega

namespace Valid

variable (h : Valid b n)
include h

theorem narrow_upper (ha : 0 ≤ a) (hw : w ∈ band a b) :
    mse n (estimate (cumulative (decay a) n)) w ≤
      4 / curvature ^ 2 * (2 * Real.exp 12) * (1 / info b n + uncertainty a b n ^ 2) := by
  have ht := estimate_risk_relative (cumulative_bounded ha n)
    (abs_le.mpr hw.1) (relative_gap hw)
  have he := (h.info_lower.trans (endpoint_anti (hw.2.1.trans hw.2.2))).trans
    (le_add_of_nonneg_left zero_le_one)
  have hp := h.ip
  have hh : 1 / (1 + endpointStrength a n) ≤ 2 * Real.exp 12 * (1 / info b n) := by
    have hs : 0 < 1 + endpointStrength a n := lt_of_lt_of_le (by positivity) he
    rw [Real.exp_neg] at he
    rw [div_le_iff₀ hs]
    field_simp at he ⊢
    linarith
  refine ht.trans ?_
  rw [mul_assoc, mul_add (2 * Real.exp 12)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hh (le_mul_of_one_le_left (sq_nonneg _)
      (by linarith [Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 12)]))) (by positivity)

theorem rule_upper (ha : 0 ≤ a) (hw : w ∈ band a b) :
    mse n (rule a b n) w ≤ upperConst * rate a b n := by
  have hp := h.ip
  rw [rule, rate]
  split_ifs with he
  · rw [min_eq_left he]
    exact (h.narrow_upper ha hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity))
  · rw [min_eq_right (le_of_not_ge he)]
    exact (h.fit_upper (band_mono ha hw)).trans (mul_le_mul
      (le_max_right _ _) (le_add_of_nonneg_left (by positivity)) (by positivity)
      upperConst_pos.le)

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
