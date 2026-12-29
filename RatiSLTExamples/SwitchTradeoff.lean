/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchBlind
import RatiSLT.ThresholdTradeoff

/-! # A finite tradeoff between errors at the atom and on the slab

Move the switch a distance a away from zero. The risk bounds
are uniform in price and atom mass and need no limiting volume
assumptions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule}

theorem switch_shift_upper (hi : BoundedInfo S) :
    ∃ b > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c a : ℝ), 0 ≤ c → 0 ≤ a →
      switchPoint c + 2 * a ≤ 1 →
      switchRisk S p n c ≤ 4 * p.val * exp (-(b * S.exposure n) * (switchPoint c + a) ^ 2) +
        4 * (1 + c) * (1 - p.val) * (2 * (1 / (b * S.exposure n)) + a ^ 2) := by
  obtain ⟨d, hd, hu⟩ := hi.segment_separation
  let b := d / 4
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b, hb, fun n hn p c a hc ha hw => ?_⟩
  have hv : 0 < switchPoint c + a := by unfold switchPoint; positivity
  obtain ⟨f, hf⟩ := contamination_test S n ⟨hv.le, by linarith⟩
  have hh : b * S.exposure n ≤ S.contrast n (point high) (point low) / 4 := by
    unfold b
    linarith only [hu n]
  obtain ⟨h₀, h₁⟩ := shifted_bounds (continuous_contaminationLaw S n) (f := f) (switch_mem hc)
    ha hw hv (mul_pos hb hn) fun u => (hf u).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hh) (sq_nonneg _))) (abs_nonneg _))
  refine ((S.pooledFamily n).optimalRisk_le (prediction.bounded c) f).trans ?_
  rw [switch_policy S n p hc f]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₀ p.property.1)
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr p.property.2)))
    (by positivity : 0 ≤ 4 * (1 + c))).trans_eq ?_
  rw [mul_add, mul_left_comm p.val,
    ← mul_assoc (4 * _) (switchPoint c), mul_assoc 4 (1 + c) (switchPoint c),
    show (1 + c) * switchPoint c = 1 from mul_inv_cancel₀ (by positivity)]
  ring

theorem switch_shift_lower (hi : BoundedInfo S) :
    ∃ b > (0 : ℝ), ∀ n (p : unitInterval) (c a : ℝ), 0 ≤ c → 0 ≤ a →
      switchPoint c + 2 * a ≤ 1 →
      min (p.val * exp (-(b * S.exposure n) * (switchPoint c + 2 * a) ^ 2))
        (2 * (1 + c) * (1 - p.val) * a ^ 2) ≤ switchRisk S p n c := by
  obtain ⟨A, hA, hm⟩ := hi.endpoint_secondMoment
  refine ⟨4 * A, by positivity, fun n p c a hc ha hw => ?_⟩
  let f := (S.pooledFamily n).posteriorAction
    (equalMeanPrior p uniformWeight 0 : Measure Population) (prediction.regret c)
  let r := exp (4 * A * S.exposure n * (switchPoint c + 2 * a) ^ 2)
  have h₀ : contaminationLaw S n 0 = S.pooled n (point high) := by
    rw [contaminationLaw, equalMeanPath_zero]
  have hh : ∀ y, 0 < contaminationLaw S n 0 y := by rw [h₀]; exact S.pooled_positive _ _
  have ht := cutRisk_tradeoff (continuous_contaminationLaw S n) f (switch_mem hc).1 ha hw
    (show 0 < r from exp_pos _) hh
  have he := S.exposure_nonneg n
  have hx := ht (by
    intro u hu
    rw [h₀]
    refine (hm n _).trans (exp_le_exp.mpr ?_)
    rw [meanGap_path, mul_pow, show (4 : ℝ) * A * S.exposure n * (switchPoint c + 2 * a) ^ 2 =
      A * S.exposure n * (2 ^ 2 * (switchPoint c + 2 * a) ^ 2) by ring]
    have := u.property.1
    gcongr
    exact hu.2)
  rw [switchRisk, optimalRisk, switch_policy S n p hc f]
  have hq := sub_nonneg.mpr p.property.2
  have hp := p.property.1
  have hz := cutRisk_nonneg (contaminationLaw S n) f (switchPoint c)
  rcases hx with h|h
  · refine (min_le_left _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left h hp) (mul_nonneg hq (integral_nonneg hz)))
      (by positivity : 0 ≤ 4 * (1 + c)))
    rw [neg_mul, exp_neg]
    unfold r switchPoint
    exact le_of_eq (by field_simp)
  refine (min_le_right _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (mul_nonneg hp (hz 0))
    (mul_le_mul_of_nonneg_left h hq)) (by positivity : 0 ≤ 4 * (1 + c)))
  exact le_of_eq (by ring)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
