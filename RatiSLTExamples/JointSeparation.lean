/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryFit

/-!
# What do the same two counts say about the speed?

For two candidate signals x and y the late count also sees the speed
gap multiplied by min(|x|,|y|) and by log n, unless the signals
already differ enough for the original separation estimate to apply.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open BinaryRegression Contrast Set

def speedDistance (w v : ℝ × ℝ) := min |w.1| |v.1| * |v.2 - w.2|

def jointGap (n : ℕ) (w v : ℝ × ℝ) :=
  max |w.1 - v.1| (logSize n * speedDistance w v)

variable {n : ℕ} {w v : ℝ × ℝ}

theorem speedDistance_symm (w v : ℝ × ℝ) : speedDistance w v = speedDistance v w := by
  rw [speedDistance, speedDistance, min_comm, abs_sub_comm]

theorem jointGap_symm (n : ℕ) (w v : ℝ × ℝ) : jointGap n w v = jointGap n v w := by
  rw [jointGap, jointGap, speedDistance_symm, abs_sub_comm]

private theorem increase {x y a b r t : ℝ} (ht : 1 ≤ t) (hb : b ≤ 1 / 2)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (he : y - x ≤ r)
    (hs : 2 * r ≤ Real.log t * (b - a) * x) :
    r ≤ t ^ (1 / 2 - a) * x - t ^ (1 / 2 - b) * y := by
  have hp := zero_lt_one.trans_le ht
  have hd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Real.log t * (b - a))) hx
  rw [← Real.rpow_def_of_pos hp] at hd
  have hu : r ≤ t ^ (b - a) * x - y := by linarith only [hd, he, hs]
  rw [show 1 / 2 - a = 1 / 2 - b + (b - a) by ring, Real.rpow_add hp, mul_assoc, ← mul_sub]
  exact hu.trans (le_mul_of_one_le_left (hr.trans hu)
    (Real.one_le_rpow ht (sub_nonneg.mpr hb)))

private theorem late_log {i : Fin n} (hi : n.sqrt ≤ i.val) :
    logSize n ≤ 2 * Real.log (i.val + 1 : ℝ) := by
  have he := (logSize_sqrt n).trans (mul_le_mul_of_nonneg_left
    (logSize_mono hi) (by norm_num))
  simpa only [logSize, Nat.cast_add, Nat.cast_one] using he

private theorem ordered_speed (hn : 1 ≤ n) (hl : 4 ≤ logSize n)
    (hw : w ∈ domain) (hv : v ∈ domain) (ho : w.2 ≤ v.2)
    (he : |w.1 - v.1| ≤ logSize n * speedDistance w v / 4) :
    slope n * (logSize n * speedDistance w v / 4) ≤
      |drift (predictor n w) (late n) - drift (predictor n v) (late n)| := by
  let r := logSize n * speedDistance w v / 4
  change |w.1 - v.1| ≤ r at he
  have hr : 0 ≤ r := (abs_nonneg _).trans he
  have ht : slope n * r ≤ 2 * curvature * strength (late n) * r := by
    have hc := curvature_pos
    apply mul_le_mul_of_nonneg_right _ hr
    unfold slope
    linarith only [mul_le_mul_of_nonneg_left (late_lower hn hl) hc.le, mul_pos hc
      (by linarith only [hl] : 0 < logSize n)]
  have hs (i : Fin n) (hi : n.sqrt ≤ i.val) :
      2 * r ≤ Real.log (i.val + 1 : ℝ) * (v.2 - w.2) * |w.1| := by
    have hh : 0 ≤ logSize n := by linarith
    have hd := sub_nonneg.mpr ho
    unfold r speedDistance
    rw [abs_of_nonneg hd]
    linarith only [mul_le_mul_of_nonneg_right (late_log hi)
      (mul_nonneg hd (abs_nonneg w.1)), mul_le_mul_of_nonneg_left
        (min_le_left |w.1| |v.1|) (mul_nonneg hh hd)]
  rcases le_total 0 w.1 with hx | hx
  · refine ht.trans ((drift_lower hw hv hr _ ?_).trans (le_abs_self _))
    intro i
    rw [late]
    split_ifs with hi
    · exact Or.inl rfl
    refine Or.inr ⟨exposure_pos _, ?_⟩
    rw [predictor_factor, predictor_factor, ← mul_sub]
    have hu := hs i (le_of_not_gt hi)
    rw [abs_of_nonneg hx] at hu
    exact mul_le_mul_of_nonneg_left (increase (by simp) hv.2.2 hx hr
      (by linarith only [(abs_le.mp he).1] : v.1 - w.1 ≤ r) hu) (exposure_pos i).le
  rw [abs_sub_comm (drift _ _)]
  refine ht.trans ((drift_lower hv hw hr _ ?_).trans (le_abs_self _))
  intro i
  rw [late]
  split_ifs with hi
  · exact Or.inl rfl
  refine Or.inr ⟨exposure_pos _, ?_⟩
  rw [predictor_factor, predictor_factor, ← mul_sub]
  have hu := hs i (le_of_not_gt hi)
  rw [abs_of_nonpos hx] at hu
  have hh := increase (by simp) hv.2.2 (neg_nonneg.mpr hx) hr
    (by linarith only [(abs_le.mp he).2] : -v.1 - -w.1 ≤ r) hu
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (exposure_pos i).le

theorem joint_separation (hn : 1 ≤ n) (hl : 4 ≤ logSize n)
    (hw : w ∈ domain) (hv : v ∈ domain) :
    ∃ j, slope n / 4 * jointGap n w v ≤
      |drift (predictor n w) (weights n j) - drift (predictor n v) (weights n j)| := by
  rcases le_total (logSize n * speedDistance w v / 4) |w.1 - v.1| with he | he
  · obtain ⟨j, hj⟩ := separates hn hl w hw v hv
    have hu : jointGap n w v ≤ 4 * |w.1 - v.1| :=
      max_le (by linarith only [abs_nonneg (w.1 - v.1)]) (by linarith only [he])
    refine ⟨j, le_trans ?_ hj⟩
    linarith only [mul_le_mul_of_nonneg_left hu (slope_pos hl).le]
  rw [jointGap, max_eq_right (by linarith only [he, abs_nonneg (w.1 - v.1)])]
  refine ⟨true, ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  rcases le_total w.2 v.2 with ho | ho
  · exact ordered_speed hn hl hw hv ho he
  rw [speedDistance_symm, abs_sub_comm (drift _ _)]
  exact ordered_speed hn hl hv hw ho (by rwa [speedDistance_symm, abs_sub_comm])

end Rati.SLT.DiscountProbe.Ages
