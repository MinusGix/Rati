/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionScale

/-!
# Scales for the frequentist mean of a singular posterior cost

Averaging the posterior at zero over action records changes the scale
in the reward direction. The logarithm from the bias integral remains.
All definitions below apply to a single finite experiment.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open ShiftedQuadratic

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

def width := Real.log (2 + D.biasScale / D.zeroScale)

def inflation := Real.log (8 * D.width)

def meanBase := 2 + D.zeroScale / D.inflation

def meanScale := minimum D.meanBase D.biasScale D.slope

/-- Uniform order of the expected posterior squared reward at zero. -/
def meanRate := (D.meanScale * D.width)⁻¹

theorem zeroScale_ge_two : 2 ≤ D.zeroScale := D.rewardScale_ge.trans D.zeroScale_ge

theorem width_ge : 1 / 2 ≤ D.width := by
  have h := div_pos D.biasScale_pos D.zeroScale_pos
  exact (show 1 / 2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]).trans
    (Real.log_le_log (by norm_num) (le_add_of_nonneg_right h.le))

theorem width_pos : 0 < D.width := lt_of_lt_of_le (by norm_num) D.width_ge

theorem width_le : D.width ≤ 1 + D.biasScale / D.zeroScale := by
  have h := div_pos D.biasScale_pos D.zeroScale_pos
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

theorem inflation_ge : 1 ≤ D.inflation := by
  have h : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_gt_d9]
  exact h.trans (Real.log_le_log (by norm_num) (by linarith only [D.width_ge]))

theorem inflation_pos : 0 < D.inflation := zero_lt_one.trans_le D.inflation_ge

theorem exp_inflation : Real.exp D.inflation = 8 * D.width :=
  Real.exp_log (by have := D.width_pos; positivity)

theorem inflation_sq : D.inflation ^ 2 ≤ 32 * D.biasScale := by
  have h := D.width_pos
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (8 * D.width))
  rw [Real.log_sqrt (by positivity)] at h₁
  have h₂ : D.width ≤ D.biasScale := by
    refine D.width_le.trans ?_
    have hp := D.zeroScale_pos
    have hA := D.biasScale_ge
    rw [← le_sub_iff_add_le', div_le_iff₀ hp]
    nlinarith [D.zeroScale_ge_two]
  have hu : D.inflation ≤ 2 * Real.sqrt (8 * D.width) := by unfold inflation; linarith
  refine (pow_le_pow_left₀ D.inflation_pos.le hu 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

theorem inflation_mul : D.inflation * D.zeroScale ≤ 8 * (D.zeroScale + D.biasScale) := by
  have he : D.inflation ≤ 8 * (1 + D.biasScale / D.zeroScale) := by
    have := D.width_pos
    unfold inflation
    linarith only [D.width_le, Real.log_le_sub_one_of_pos (by positivity : 0 < 8 * D.width)]
  refine (mul_le_mul_of_nonneg_right he D.zeroScale_pos.le).trans_eq ?_
  have := D.zeroScale_pos
  field_simp

theorem meanBase_ge : 2 ≤ D.meanBase :=
  le_add_of_nonneg_right (div_pos D.zeroScale_pos D.inflation_pos).le

theorem meanScale_pos : 0 < D.meanScale :=
  lt_of_lt_of_le (by linarith only [D.meanBase_ge] : 0 < D.meanBase)
    (minimum_ge D.biasScale_pos.le _ _)

theorem meanRate_pos : 0 < D.meanRate := inv_pos.mpr (mul_pos D.meanScale_pos D.width_pos)

theorem meanScale_le : D.meanScale ≤ 3 * D.zeroScale := by
  have h : D.zeroScale / D.inflation ≤ D.zeroScale :=
    div_le_self D.zeroScale_pos.le D.inflation_ge
  have he : D.meanScale = 2 + D.zeroScale / D.inflation + D.zeroScale - D.rewardScale := by
    unfold meanScale meanBase zeroScale minimum
    ring
  linarith only [D.zeroScale_pos, D.rewardScale_ge, he, h]

theorem meanScale_compare :
    D.zeroScale + D.biasScale ≤ 16 * (D.meanScale + D.biasScale) := by
  have hd := D.zeroScale_pos
  have ha := D.biasScale_pos
  rcases le_total D.zeroScale D.biasScale with h | h
  · linarith only [h, ha, D.meanScale_pos]
  have he : D.inflation ≤ 16 := (mul_le_mul_iff_left₀ hd).mp
    (by linarith only [D.inflation_mul, h])
  have hl : D.zeroScale ≤ 16 * (D.zeroScale / D.inflation) := by
    rw [← mul_div_assoc, le_div_iff₀ D.inflation_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right he hd.le
  have hl' : D.meanBase ≤ D.meanScale := minimum_ge ha.le _ _
  unfold meanBase at hl'
  linarith

theorem second_comparison :
    let E := evidence D.zeroScale D.biasScale
    let S := second D.meanScale D.biasScale
    (1 / 2) * D.meanRate ≤ S / E ∧ S / E ≤ 4 * D.meanRate := by
  have hp := D.meanScale_pos
  have hd := D.zeroScale_pos
  have ha := D.biasScale_pos
  have hw := D.width_pos
  have he : second D.meanScale D.biasScale / evidence D.zeroScale D.biasScale =
      D.meanRate * (Real.sqrt (D.zeroScale + D.biasScale) /
        Real.sqrt (D.meanScale + D.biasScale)) := by
    change (D.meanScale * _)⁻¹ / (D.width / _) = (D.meanScale * D.width)⁻¹ * _
    field_simp
  dsimp only
  rw [he, mul_comm (1 / 2 : ℝ), mul_comm (4 : ℝ)]
  constructor
  · refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr ?_) D.meanRate_pos.le
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [D.meanScale_le, hd, ha]
  · refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ?_) D.meanRate_pos.le
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [D.meanScale_compare]

/-- Squared predictor size plus twice squared distance in (x, xy). -/
def energyAt (w : ℝ × ℝ) := quad D.rewardScale D.biasScale D.slope w.2 * w.1 ^ 2

/-- Local quadratic used to integrate the mean posterior density. -/
def meanEnergy (w : ℝ × ℝ) := quad D.meanBase D.biasScale D.slope w.2 * w.1 ^ 2

theorem energy_eq (w : ℝ × ℝ) : D.energyAt w =
    strength (D.logits w.1 w.2) + 2 * (w.1 ^ 2 + (w.1 * w.2) ^ 2) := by
  rw [energyAt, ← at_amplitude]
  have h : strength (D.logits w.1 w.2) = strength (D.mismatch w.2) * w.1 ^ 2 := by
    simp only [strength, logits, mul_pow, Finset.sum_mul]
  rw [h]
  ring

theorem energy_ge (w : ℝ × ℝ) : strength (D.logits w.1 w.2) ≤ D.energyAt w := by
  rw [energy_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem energy_nonneg (w : ℝ × ℝ) : 0 ≤ D.energyAt w :=
  (strength_nonneg _).trans (D.energy_ge w)

theorem zeroScale_mul {w : ℝ × ℝ} (hy : |w.2| ≤ 1) :
    D.zeroScale * w.1 ^ 2 ≤ D.energyAt w := by
  have h := D.zeroScale_min.2 (Set.mem_image_of_mem _ (abs_le.mp hy))
  rw [energyAt, ← D.at_amplitude]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem energy_compare (w : ℝ × ℝ) : D.energyAt w ≤ D.inflation * D.meanEnergy w := by
  have ht : D.rewardScale ≤ D.inflation * D.meanBase := by
    rw [meanBase, mul_add, mul_div_cancel₀ _ D.inflation_pos.ne']
    linarith only [D.inflation_pos, D.zeroScale_ge]
  unfold energyAt meanEnergy quad
  rw [← mul_assoc, mul_add D.inflation]
  exact mul_le_mul_of_nonneg_right (add_le_add ht (le_mul_of_one_le_left
    (mul_nonneg D.biasScale_pos.le (sq_nonneg _)) D.inflation_ge)) (sq_nonneg _)

end Rati.SLT.DiscountProbe.Intervention
