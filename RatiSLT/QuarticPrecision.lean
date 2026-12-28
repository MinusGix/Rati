/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuarticReports
import RatiSLT.ModerateReport

/-! # Pathwise precision at the exact information scale

For every bounded array with diverging information and sublogarithmic
squared standardized scores, the error is o((1 + ∑ dᵢ⁴) / t^q)
for every q < 2. At harmonic decay the fourth-power sum stays bounded.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u v t r : ℝ}
  {g : ℝ → ℝ} {D : Design} {a : (n : ℕ) → Fin n → Bool} {q : ℝ}
open Observable ProductModel

theorem fourth_le (hd : ∀ i, |d i| ≤ 1) : fourthStrength d ≤ strength d := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2)

theorem exact_tilt_sq (d : ι → ℝ) (a : ι → Bool) :
    exactTilt d a ^ 2 = score d 0 a ^ 2 / strength d := by
  rw [exactTilt, div_pow, Real.sq_sqrt (strength_nonneg _)]

theorem stretch_compare (ht : 2 ≤ strength d) (a : ι → Bool) :
    stretch (exactTilt d a) ≤ stretch (tilt d a) ^ 2 := by
  have hp := zero_lt_two.trans_le ht
  rw [stretch, stretch, ← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, exact_tilt_sq,
    tilt, div_pow, root_sq, ← mul_div_assoc]
  push_cast
  apply div_le_div_of_nonneg_right _ curvature_pos.le
  rw [div_le_div_iff₀ hp (time_pos _), time]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (score d 0 a))]

theorem precision_compare (ht : 2 ≤ strength d) (a : ι → Bool)
    (hc : 0 ≤ M) (k : ℕ) (q : ℝ) :
    time d ^ q / (1 + fourthStrength d) *
      (M * stretch (exactTilt d a) ^ k / precision d) ≤
    time d ^ (q - 1) * (4 * M * stretch (tilt d a) ^ (2 * k) / time d) := by
  have hp := zero_lt_two.trans_le ht
  have hs := fourth_nonneg d
  have hh := time_pos d
  have h₁ := zero_le_one.trans (stretch_one (exactTilt d a))
  have h₂ := zero_le_one.trans (stretch_one (tilt d a))
  rw [precision, Real.rpow_sub hh, Real.rpow_one, pow_mul]
  field_simp
  have he : time d ^ 2 ≤ 4 * strength d ^ 2 := by
    unfold time
    nlinarith only [ht]
  have hv := mul_le_mul he (pow_le_pow_left₀ h₁ (stretch_compare ht a) k)
    (pow_nonneg h₁ k) (by positivity)
  nlinarith only [hv, mul_le_mul_of_nonneg_left hv hc]

namespace SublogScore
variable (h : SublogScore D a)
include h

theorem precision_limit (hq : q < 2) (hc : 0 ≤ M) (k : ℕ) :
    Tendsto (fun n => time (D n) ^ q / (1 + fourthStrength (D n)) *
      (M * stretch (exactTilt (D n) (a n)) ^ k / precision (D n))) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (h.stretch_limit (show q - 1 < 1 by linarith only [hq]) (2 * k)
    (4 * M))
  · filter_upwards [h.strength_top.eventually (eventually_gt_atTop 0)] with n hn
    have h₁ := fourth_nonneg (D n)
    have h₂ := time_pos (D n)
    have h₃ := precision_pos hn
    have h₄ := zero_le_one.trans (stretch_one (exactTilt (D n) (a n)))
    positivity
  filter_upwards [h.strength_top.eventually (eventually_ge_atTop 2)]
    with n hn using precision_compare hn _ hc _ _

theorem precise (hq : q < 2) (hg : Observable g) :
    Tendsto (fun n => time (D n) ^ q / (1 + fourthStrength (D n)) *
      (exactReport (D n) (exactTilt (D n) (a n)) g -
        ∫ u, g u ∂gaussianReal (exactTilt (D n) (a n)) 1)) atTop (𝓝 0) := by
  have hh := h.precision_limit one_lt_two (size_nonneg 1) 1
  simp only [Real.rpow_one, pow_one] at hh
  have hc : 0 ≤ coeff g := mul_nonneg
    (mul_nonneg zero_le_two (add_nonneg zero_le_one (size_nonneg 1))) (size_nonneg _)
  refine squeeze_zero_norm' ?_ (h.precision_limit hq hc 2)
  filter_upwards [h.strength_top.eventually (eventually_gt_atTop 0),
    hh.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn he
  have hp := time_pos (D n)
  have hf := fourth_nonneg (D n)
  have hu : 1 ≤ time (D n) / (1 + fourthStrength (D n)) :=
    (one_le_div (by positivity)).mpr (add_le_add one_le_two (fourth_le (h.bounded n)))
  have h₁ := precision_pos hn
  have h₂ := zero_le_one.trans (stretch_one (exactTilt (D n) (a n)))
  have hv := size_nonneg 1
  have hq' : 0 < time (D n) ^ q / (1 + fourthStrength (D n)) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq']
  exact mul_le_mul_of_nonneg_left
    (exact_report_error hg (h.bounded n) hn ((le_mul_of_one_le_left (by positivity) hu).trans he))
    hq'.le

end SublogScore
end Rati.SLT.DiscountProbe.Local
