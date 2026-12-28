/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedPair

/-!
# Two contrasts separate the speed exponentially

If the signal is at least δ in magnitude, a speed shift d creates a
discrepancy of at least δ (exp(d log n / 2) - 1) / 2 at late ages,
unless the signals already differ by that much.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open BinaryRegression Contrast Set

def speedGap (n : ℕ) (w v : ℝ × ℝ) :=
  Real.exp (Real.log n / 2 * |w.2 - v.2|) - 1

private theorem increase {x y u v t r c b : ℝ} (ht : 1 ≤ t) (hb : v ≤ b)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (he : y - x ≤ r)
    (hs : 2 * r ≤ x * (Real.exp c - 1)) (hc : c ≤ Real.log t * (v - u)) :
    r ≤ t ^ (b - u) * x - t ^ (b - v) * y := by
  have hp := zero_lt_one.trans_le ht
  have hd := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) hx
  rw [← Real.rpow_def_of_pos hp] at hd
  have hu : r ≤ t ^ (v - u) * x - y := by linarith only [hd, he, hs]
  rw [show b - u = b - v + (v - u) by ring, Real.rpow_add hp, mul_assoc, ← mul_sub]
  exact hu.trans (le_mul_of_one_le_left (hr.trans hu)
    (Real.one_le_rpow ht (sub_nonneg.mpr hb)))

variable {n : ℕ} {δ a b : ℝ} {w v : ℝ × ℝ}

theorem speedGap_symm (n : ℕ) (w v : ℝ × ℝ) : speedGap n w v = speedGap n v w := by
  rw [speedGap, speedGap, abs_sub_comm]

namespace Valid

variable (h : Valid b n)
include h

theorem speedGap_nonneg (w v : ℝ × ℝ) : 0 ≤ speedGap n w v :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (half_pos h.lp).le (abs_nonneg _)))

private theorem ordered_speed (hw : w ∈ band 0 b) (hv : v ∈ band 0 b)
    (ho : w.2 ≤ v.2) (hs : δ ≤ |w.1|) (he : |w.1 - v.1| ≤ δ / 2 * speedGap n w v) :
    sensitivity b n * (δ / 2 * speedGap n w v) ≤
      |drift (predictor n w) (pair b n true) - drift (predictor n v) (pair b n true)| := by
  let r := δ / 2 * speedGap n w v
  change |w.1 - v.1| ≤ r at he
  have hr := (abs_nonneg _).trans he
  have hu : r / (1 + 2 * load b n) ≤ r := div_le_self hr (by linarith [h.four])
  have hx : 2 * r ≤ |w.1| * (Real.exp (Real.log n / 2 * (v.2 - w.2)) - 1) := by
    have ht := mul_le_mul_of_nonneg_right hs (h.speedGap_nonneg w v)
    unfold r
    simp only [speedGap, abs_sub_comm w.2, abs_of_nonneg (sub_nonneg.mpr ho)] at ht ⊢
    linarith only [ht]
  have hl (i : Fin n) (hi : inside b n 0 i) :
      Real.log n / 2 * (v.2 - w.2) ≤ Real.log (↑(i.val+1) : ℝ) * (v.2 - w.2) := by
    have ht := Real.log_le_log (by unfold edge; positivity) (age_bounds hi).1.le
    rw [edge, Real.log_exp] at ht
    exact mul_le_mul_of_nonneg_right (by linarith only [ht, h.width_short, h.lp])
      (sub_nonneg.mpr ho)
  rcases le_total 0 w.1 with hz | hz
  · rw [abs_of_nonneg hz] at hx
    exact h.pair_separation hr hw hv fun i hi => hu.trans
      (increase (by norm_cast; omega) hv.2.2 hz hr
        (by linarith only [(abs_le.mp he).1] : v.1 - w.1 ≤ r) hx (hl i hi))
  rw [abs_of_nonpos hz] at hx
  rw [abs_sub_comm (drift _ _)]
  refine h.pair_separation hr hv hw fun i hi => hu.trans ?_
  have ht := increase (by norm_cast; omega) hv.2.2 (neg_nonneg.mpr hz) hr
    (by linarith only [(abs_le.mp he).2] : -v.1 - -w.1 ≤ r) hx (hl i hi)
  linarith only [ht]

theorem separates_speed (ha : 0 ≤ a) (hw : w ∈ visible δ a b) (hv : v ∈ visible δ a b) :
    ∃ j, sensitivity b n * (δ / 2) * speedGap n w v ≤
      |drift (predictor n w) (pair b n j) - drift (predictor n v) (pair b n j)| := by
  have hw' := band_mono ha hw.1
  have hv' := band_mono ha hv.1
  rcases le_total (δ / 2 * speedGap n w v) |w.1 - v.1| with he | he
  · obtain ⟨j, hj⟩ := h.separates w hw' v hv'
    exact ⟨j, (mul_assoc _ _ _).le.trans
      ((mul_le_mul_of_nonneg_left he h.sensitivity_pos.le).trans hj)⟩
  refine ⟨true, ?_⟩
  rw [mul_assoc]
  rcases le_total w.2 v.2 with ho | ho
  · exact h.ordered_speed hw' hv' ho hw.2 he
  rw [speedGap_symm, abs_sub_comm (drift _ _)]
  exact h.ordered_speed hv' hw' ho hv.2 (by rwa [speedGap_symm, abs_sub_comm])

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
