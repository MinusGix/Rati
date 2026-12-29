/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MixedPrediction
import RatiSLT.ExponentCeiling
import RatiSLTExamples.WindowRegret

/-! # Two unavoidable terms in the integrated regret

The atom charges for predicting low at the pure population.
The continuous prior imposes a power ceiling of one half in
the price window, even if the learner uses randomization.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {p : unitInterval} {C : ℕ → ℝ} {f : Predictor S} {α : ℝ}

theorem endpoint_charge (f : Predictor S) (p : unitInterval) (C : ℕ → ℝ) (n : ℕ) :
    4 * p.val * lowProbability S f n 0 ≤
      predictionRisk S (equalMeanPrior p uniformWeight 0) C f n := by
  have h := prediction.missedEndpoint_le (S.pooledFamily n)
    (equalMeanPrior p uniformWeight 0 : Measure Population) (f n) (C n)
  have hs : prediction.safe (point high) = 4 := by
    simpa only [equalMeanPath_zero, show (0 : unitInterval).val = 0 from rfl,
      sub_zero, mul_one] using (contamination_costs 0).1
  have he : prediction.endpoint = point high := rfl
  rw [PricedChoice.missedEndpoint, he, equalMeanPrior_mass uniformWeight_volume zero_lt_one, hs,
    mul_comm _ (4 : ℝ)] at h
  rw [lowProbability_eq, equalMeanPath_zero]
  exact h

theorem endpoint_exponent (hs : Pooled S 1) (hp : 0 < p.val)
    (h : PowerDecay S.exposure (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) α) :
    PowerDecay S.exposure (fun n => lowProbability S f n 0) α := by
  refine h.smaller (K := (4 * p.val)⁻¹) (hs.exposure.eventually (eventually_gt_atTop 0))
    (.of_forall fun n => (lowProbability_mem f n 0).1) (.of_forall fun n => ?_)
  rw [le_inv_mul_iff₀ (by positivity)]
  exact endpoint_charge _ _ _ _

theorem mixed_optimal_lower (f : Predictor S) (p : unitInterval) (C : ℕ → ℝ) (n : ℕ) :
    bestRisk S (equalMeanPrior p uniformWeight 0) C n ≤
      predictionRisk S (equalMeanPrior p uniformWeight 0) C f n :=
  (S.pooledFamily n).optimalRisk_le_mixed (prediction.bounded _) _

theorem mixed_ceiling (hi : BoundedInfo S) (hs : Pooled S 1) (hc : InWindow S C)
    (hp : 0 < p.val) (hp' : p.val < 1)
    (h : PowerDecay S.exposure (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) α) :
    α ≤ 1 / 2 := by
  refine h.window_le hs.exposure (IsBigO.trans ?_ (IsBigO.trans (hc.regret hi hs hp hp').2 ?_))
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
    have he := (windowRate_pos hn).le
    rw [one_mul, Real.norm_of_nonneg he, Real.norm_of_nonneg
      (mul_nonneg he (windowPenalty_pos _).le)]
    exact le_mul_of_one_le_right he (le_add_of_nonneg_right (sq_nonneg _))
  refine IsBigO.of_bound 1 (.of_forall fun n => ?_)
  rw [one_mul, Real.norm_of_nonneg (show 0 ≤ bestRisk S (equalMeanPrior p uniformWeight 0) C n
    from (S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _)]
  exact (mixed_optimal_lower f p C n).trans (Real.le_norm_self _)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
