/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ContaminationSwitch

/-! # Bayes regret from the atom and the switch

The slab contributes a term of order (1+C) divided by
separation. The atom contributes at most an exponential in
the squared distance from the switch, times separation in the exponent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule} {n : ℕ} {a b c : ℝ}

def switchRisk (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  (S.pooledFamily n).optimalRisk (equalMeanPrior p uniformWeight 0 : Measure Population)
    (prediction.regret c)

theorem switch_policy (S : Schedule) (n : ℕ) (p : unitInterval) (hc : 0 ≤ c)
    (f : S.Retained n → Bool) :
    let r := cutRisk (contaminationLaw S n) f (switchPoint c)
    (S.pooledFamily n).policyRisk (equalMeanPrior p uniformWeight 0 : Measure Population)
        (prediction.regret c) f =
      4 * (1 + c) * (p.val * r 0 + (1 - p.val) * ∫ x, r x) := by
  intro r
  let g := fun μ => (S.pooled n μ).expect (fun w => prediction.regret c μ (f w))
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun w _ => (S.continuous_pooled _ w).mul ?_
    exact continuous_actionRegret (prediction.reward_continuous c) _
  have he (x) : g (equalMeanPath 0 x) = 4 * (1 + c) * r x := by
    unfold g
    simp only [switch_regret hc, ProbDist.expect_const_mul]
    rfl
  have h₀ : g (point high) = 4 * (1 + c) * r 0 := by
    rw [← he 0, equalMeanPath_zero]
  change (∫ μ, g μ ∂(equalMeanPrior p uniformWeight 0 : Measure Population)) = _
  rw [equalMean_integral p uniformWeight 0 hg, h₀]
  simp_rw [he, integral_const_mul]
  change _ + _ * (_ * ∫ x, r x) = _
  ring

theorem switch_upper (p : unitInterval) (hc : 0 ≤ c)
    (hh : 0 < b) (h : b ≤ S.contrast n (point high) (point low) / 4) :
    switchRisk S p n c ≤
      4 * p.val * exp (-b * switchPoint c ^ 2) + 4 * (1 + c) * (1 - p.val) / b := by
  obtain ⟨f, hf⟩ := contamination_test S n (switch_mem hc)
  have he (u : unitInterval) : cutRisk (contaminationLaw S n) f (switchPoint c) u ≤
      |u.val - switchPoint c| * exp (-b * (u.val - switchPoint c) ^ 2) :=
    (hf u).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))) (abs_nonneg _))
  have h₀ := he 0
  rw [show (0 : unitInterval).val = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg (switch_mem hc).1,
    neg_sq] at h₀
  have hs := cutRisk_upper (continuous_contaminationLaw S n) hh (switch_mem hc) he
  refine ((S.pooledFamily n).optimalRisk_le (prediction.bounded c) f).trans ?_
  rw [switch_policy S n p hc f]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₀ p.property.1)
    (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr p.property.2)))
    (by positivity : 0 ≤ 4 * (1 + c))).trans_eq ?_
  unfold switchPoint
  field_simp

theorem switch_lower (p : unitInterval) (hc : 0 ≤ c) (ha : 0 < a) (hh : 0 < b)
    (h : ∀ u v : unitInterval, u.val + v.val ≤ 1 →
      tvDist (S.pooled n (path (point high) (point low) u))
        (S.pooled n (path (point high) (point low) v)) ≤ b * |u.val - v.val|)
    (hl : 2 * a ≤ switchPoint c) (hr : 2 * switchPoint c + 2 * a ≤ 1)
    (ht : b * (2 * a) ≤ 1 / 4) :
    (1 + c) * (1 - p.val) * a ^ 2 ≤ switchRisk S p n c := by
  let v : unitInterval := ⟨switchPoint c, switch_mem hc⟩
  let f := (S.pooledFamily n).posteriorAction
    (equalMeanPrior p uniformWeight 0 : Measure Population) (prediction.regret c)
  have he (u : unitInterval) (hu : |u.val - v.val| ≤ 2 * a) :
      tvDist (contaminationLaw S n u) (contaminationLaw S n v) ≤ 1 / 4 := by
    simp only [contaminationLaw, contamination_path]
    refine (h u v ?_).trans ((mul_le_mul_of_nonneg_left hu hh.le).trans ht)
    change 2 * v.val + 2 * a ≤ 1 at hr
    linarith only [(abs_le.mp hu).2, hr]
  have hv : v.val + 2 * a ≤ 1 := by
    change switchPoint c + 2 * a ≤ 1
    linarith only [hl, hr, ha]
  have hm := cutRisk_lower (continuous_contaminationLaw S n) f ha hl hv he
  rw [switchRisk, optimalRisk, switch_policy S n p hc f]
  have hn := mul_nonneg p.property.1 (cutRisk_nonneg (contaminationLaw S n) f (switchPoint c) 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_of_le hn (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr p.property.2)))
    (by positivity : 0 ≤ 4 * (1 + c)))
  exact le_of_eq (by ring)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
