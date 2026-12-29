/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PosteriorPredictor
import RatiSLT.OptimalParts

/-! # Finite risk under a different prior

The learner minimizes posterior regret for mass P. The
evaluation prior can put any mass p on the pure population,
even zero or one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {n : ℕ} {C : ℕ → ℝ} {P : ℕ → unitInterval} {B k L c d : ℝ}

theorem prior_mismatch (h : Geometry (contaminationLaw S n) (S.exposure n) k L)
    (hk : 0 < k) (hl : 0 < L) (hn : 0 < S.exposure n) (hc : 2 ≤ C n)
    (hp : (P n).val < 1) (p : unitInterval) :
    let U := switchLog (P n) (S.exposure n) (C n)
    predictionRisk S (equalMeanPrior p uniformWeight 0) C (mixedPosterior S P C) n ≤
      4 * (p.val / exp U + switchUnit p (S.exposure n) (C n)) * partBound k L U := by
  intro U
  have hc' := zero_le_two.trans hc
  have hw : 0 < switchPoint (C n) := by unfold switchPoint; positivity
  have hu := switchLog_nonneg (P n) hn.le hc'
  obtain ⟨hx, hy⟩ := h.optimal_parts (posterior_optimal hp hn hc') hn hk hl hu hw
    (switch_third hc)
  rw [posterior_parts S P hn hc', mul_assoc 4, add_mul, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left hy
    (switchUnit_nonneg p hn.le hc'))) (by norm_num)
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (exp_pos U)).mpr hx) p.property.1

theorem switchUnit_sqrt (p : unitInterval) (hb : 0 < B) (hc : 0 ≤ c)
    (hr : resolutionCost B c ≤ 1) : switchUnit p B c ≤ 1 / √B := by
  have h₁ := mul_le_of_le_one_left (by positivity : 0 ≤ 1 + c)
    (sub_le_self 1 p.property.1)
  have h₂ := (div_le_one (sqrt_pos_of_pos hb)).mp hr
  rw [switchUnit]
  refine (div_le_div_of_nonneg_right (h₁.trans h₂) hb.le).trans_eq ?_
  rw [div_eq_div_iff (ne_of_gt hb) (ne_of_gt (sqrt_pos_of_pos hb)), mul_self_sqrt hb.le,
    one_mul]

theorem calibrated_bound (h : Geometry (contaminationLaw S n) (S.exposure n) k L)
    (hk : 0 < k) (hl : 0 < L) (hn : 1 < S.exposure n) (hg : 1 ≤ log (S.exposure n))
    (hc : 2 ≤ C n) (hr : resolutionCost (S.exposure n) (C n) ≤ 1)
    (hd : 0 ≤ d) (p : unitInterval) :
    let B := S.exposure n
    predictionRisk S (equalMeanPrior p uniformWeight 0) C (calibrated S C d) n ≤
      4 * partBound k L d * (log B / B ^ d + log B / √B) := by
  have hn' := zero_lt_one.trans hn
  have hc' := zero_le_two.trans hc
  refine (prior_mismatch (P := tuning S C d) h hk hl hn' hc (tunedMass_lt _ _ _) p).trans ?_
  rw [tuning, tuned_log hn hc' hd, mul_comm d, ← rpow_def_of_pos hn', mul_comm _ d]
  have hu := mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right p.property.2 (rpow_pos_of_pos hn' d).le)
    (switchUnit_sqrt p hn' hc' hr)) (show (0 : ℝ) ≤ 4 by norm_num)
  have h₀ := p.property.1
  have h₁ := switchUnit_nonneg p hn'.le hc'
  have h₂ := upperFactor_pos k L
  refine (mul_le_mul hu (partBound_log k L d hg) (by unfold partBound; positivity)
    (by positivity)).trans_eq ?_
  ring

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
