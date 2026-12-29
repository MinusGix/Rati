/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchSlab

/-! # Learning an interior switch

When the switch is at least a sufficiently large multiple of
sqrt(log B / B) from the endpoint, errors at the atom can be
kept below the cost of resolving the switch on the slab.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule}

theorem slow_switch_bounds (hi : BoundedInfo S) :
    ∃ k > (0 : ℝ), ∃ d > (0 : ℝ), ∃ b > (0 : ℝ),
      ∀ n, 0 < S.exposure n → 1 ≤ log (S.exposure n) → ∀ (p : unitInterval) (c : ℝ), 2 ≤ c →
      c ^ 2 * log (S.exposure n) / S.exposure n ≤ k →
        d * (1 - p.val) * (c / S.exposure n) ≤ switchRisk S p n c ∧
          switchRisk S p n c ≤ b * (c / S.exposure n) := by
  obtain ⟨a, ha, hu⟩ := switch_exponential hi
  obtain ⟨d, hd, hl⟩ := switch_scale_lower hi
  refine ⟨min 1 a / 4, by positivity, d, hd, 4 + 8 / a, by positivity,
    fun n hn he p c hc h => ?_⟩
  have hp := p.property
  have hc' : 0 < c := by linarith
  have hc₁ : 1 + c ≤ 2 * c := by linarith
  have hr : (1 + c) ^ 2 * log (S.exposure n) ≤ min 1 a * S.exposure n := by
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc₁ 2)
      (zero_le_one.trans he)) ?_
    linarith only [(div_le_iff₀ hn).mp h]
  constructor
  · have hh : (1 + c) / S.exposure n ≤ switchPoint c := by
      unfold switchPoint
      have hv := (le_mul_of_one_le_right (sq_nonneg _) he).trans
        (hr.trans (mul_le_of_le_one_left hn.le (min_le_left _ _)))
      field_simp
      linarith only [hv]
    have hh' := hl n hn p c hc
    rw [switchScale, min_eq_right hh] at hh'
    refine le_trans ?_ hh'
    have := sub_nonneg.mpr hp.2
    gcongr
    linarith
  have hb : exp (-(a * S.exposure n) * switchPoint c ^ 2) ≤ (S.exposure n)⁻¹ := by
    have hh : log (S.exposure n) ≤ a * S.exposure n * switchPoint c ^ 2 := by
      unfold switchPoint
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
    rw [← exp_log hn, ← exp_neg, exp_log hn, neg_mul, exp_le_exp]
    exact neg_le_neg hh
  refine (hu n hn p c hc'.le).trans ?_
  rw [add_mul (4 : ℝ) (8 / a)]
  apply add_le_add
  · rw [mul_assoc, div_eq_mul_inv]
    have hp₁ := hp.1
    have hp₂ : p.val ≤ c := by linarith [hp.2]
    gcongr
  have hp₁ : 1 - p.val ≤ 1 := sub_le_self _ hp.1
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hc₁ (by norm_num : (0 : ℝ) ≤ 4)) hp₁
      (sub_nonneg.mpr hp.2) (by positivity)) (by positivity : 0 ≤ a * S.exposure n)) ?_
  exact le_of_eq (by field_simp; norm_num)

theorem slow_switch_region (hi : BoundedInfo S) (hs : Pooled S 1) :
    ∃ k > (0 : ℝ), ∀ (p : unitInterval), p.val < 1 → ∀ C : ℕ → ℝ,
      (∀ᶠ n in atTop, 2 ≤ C n) →
      (∀ᶠ n in atTop, C n ^ 2 * log (S.exposure n) / S.exposure n ≤ k) →
      bestRisk S (equalMeanPrior p uniformWeight 0) C =Θ[atTop] fun n => C n / S.exposure n := by
  obtain ⟨k, hk, d, hd, b, _, hh⟩ := slow_switch_bounds hi
  refine ⟨k, hk, fun p hp C hc h => Spike.order_of_bounds (b := b)
    (mul_pos hd (sub_pos.mpr hp)) ?_ ?_⟩
  · filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc] with n hn hl
    exact div_pos (zero_lt_two.trans_le hl) hn
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp hs.exposure).eventually (eventually_ge_atTop 1), hc, h]
    with n hn he hl hr using hh n hn he p _ hl hr

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
