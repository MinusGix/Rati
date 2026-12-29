/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.VanishingAtom
import RatiSLTExamples.EndpointExponent
import RatiSLTExamples.PosteriorPredictor

/-! # Evaluating one randomized predictor under different priors

In Fisher units the risk is affine in the evaluation odds.
The intercept is the loss under the uniform prior. The slope
charges for choosing low at the pure high population.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

def scaledPolicy (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) (p : unitInterval) :=
  predictionRisk S (equalMeanPrior p uniformWeight 0) C f n / fisherUnit S p n (C n)

def alarmCost (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :=
  2 * S.contaminationFisher n / (1 + C n) * lowProbability S f n 0

theorem mixed_decomposition (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ)
    (p : unitInterval) :
    predictionRisk S (equalMeanPrior p uniformWeight 0) C f n =
      4 * p.val * lowProbability S f n 0 +
        (1 - p.val) * predictionRisk S (equalMeanPrior 0 uniformWeight 0) C f n := by
  let g := fun μ => (S.pooled n μ).expect fun y =>
    mixedLoss (prediction.regret (C n)) μ (f n y)
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun y _ => (S.continuous_pooled _ y).mul ?_
    change Continuous fun μ => ∑ i, f n y i * prediction.regret (C n) μ i
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul (continuous_actionRegret (prediction.reward_continuous (C n)) i)
  have he : g (point high) = 4 * lowProbability S f n 0 := by
    have hh := pointRisk_eq f n C 0
    change g (equalMeanPath 0 0) = _ at hh
    simpa [equalMeanPath_zero, location] using hh
  have hh (q : unitInterval) := equalMean_integral q uniformWeight 0 hg
  change (∫ μ, g μ ∂(equalMeanPrior p uniformWeight 0 : Measure Population)) =
    _ + _ * ∫ μ, g μ ∂(equalMeanPrior 0 uniformWeight 0 : Measure Population)
  rw [hh p, hh 0, he, show (0 : unitInterval).val = 0 from rfl]
  ring

theorem alarmCost_nonneg (hc : 0 ≤ C n) (f : Predictor S) : 0 ≤ alarmCost S C f n :=
  mul_nonneg (div_nonneg (mul_nonneg zero_le_two (S.fisher_nonneg n))
    (by positivity)) (lowProbability_mem f n 0).1

theorem scaledPolicy_affine (hp : p.val < 1) (hn : 0 < S.contaminationFisher n)
    (hc : 0 ≤ C n) (f : Predictor S) :
    scaledPolicy S C f n p = scaledPolicy S C f n 0 + atomOdds p * alarmCost S C f n := by
  have hv := sub_pos.mpr hp
  rw [scaledPolicy, mixed_decomposition, scaledPolicy, atomOdds, alarmCost, fisherUnit, fisherUnit,
    show (0 : unitInterval).val = 0 from rfl, sub_zero]
  field_simp
  ring

theorem scaledPolicy_lower (hp : p.val < 1) (hn : 0 < S.exposure n)
    (hc : 0 ≤ C n) (f : Predictor S) :
    switchRisk S p n (C n) / fisherUnit S p n (C n) ≤ scaledPolicy S C f n p :=
  div_le_div_of_nonneg_right (mixed_optimal_lower f p C n) (fisherUnit_pos hp hn hc).le

theorem scaledPolicy_posterior (S : Schedule) (C : ℕ → ℝ) (P : ℕ → unitInterval) (n : ℕ) :
    scaledPolicy S C (mixedPosterior S P C) n (P n) =
      switchRisk S (P n) n (C n) / fisherUnit S (P n) n (C n) := by
  rw [scaledPolicy, posterior_average]
  rfl

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
