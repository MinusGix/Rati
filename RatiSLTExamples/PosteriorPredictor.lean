/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MixedPrediction
import RatiSLTExamples.TunedPrior

/-! # Evaluate a posterior rule against any population or prior

A deterministic posterior rule is a special case of a
randomized predictor. Its training prior can change with the
horizon while the evaluation prior stays fixed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {C : ℕ → ℝ} {n : ℕ}

def mixedPosterior (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ) : Predictor S :=
  fun n y => ProbDist.dirac (posteriorSwitch S (P n) n (C n) y)

def tuning (S : Schedule) (C : ℕ → ℝ) (d : ℝ) (n : ℕ) :=
  tunedMass (S.exposure n) (C n) d

def calibrated (S : Schedule) (C : ℕ → ℝ) (d : ℝ) : Predictor S :=
  mixedPosterior S (tuning S C d) C

theorem posterior_point (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ)
    (n : ℕ) (v : unitInterval) :
    pointRisk S C (mixedPosterior S P C) n v = conditionalRisk S (P n) n (C n) v := by
  simp only [pointRisk, mixedPosterior, mixedLoss, ProbDist.expect_dirac, conditionalRisk]

theorem posterior_mixed_maximum (S : Schedule) (P : ℕ → unitInterval) (hc : 0 ≤ C n) :
    mixedMaximum S C (mixedPosterior S P C) n = posteriorMaximum S (P n) n (C n) := by
  simp only [mixedMaximum, posterior_point]
  exact (conditionalRisk_max S (P n) n hc).csSup_eq

theorem posterior_average (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ)
    (n : ℕ) (p : unitInterval) :
    predictionRisk S (equalMeanPrior p uniformWeight 0) C (mixedPosterior S P C) n =
    (S.pooledFamily n).policyRisk (equalMeanPrior p uniformWeight 0 : Measure Population)
      (prediction.regret (C n)) (posteriorSwitch S (P n) n (C n)) := by
  simp only [predictionRisk, PricedChoice.ruleRisk, mixedPosterior, policyRisk, mixedLoss,
    ProbDist.expect_dirac]

theorem posterior_parts (S : Schedule) (P : ℕ → unitInterval)
    (hn : 0 < S.exposure n) (hc : 0 ≤ C n) (p : unitInterval) :
    let g := posteriorSwitch S (P n) n (C n)
    let H := S.exposure n * ∫ x, cutRisk (contaminationLaw S n) g (switchPoint (C n)) x
    predictionRisk S (equalMeanPrior p uniformWeight 0) C (mixedPosterior S P C) n =
      4 * (p.val * miss (contaminationLaw S n 0) g + switchUnit p (S.exposure n) (C n) * H) := by
  rw [posterior_average, switch_policy S n p hc, cutRisk_miss_zero _ _ (switch_mem hc).1]
  unfold switchUnit switchPoint
  field_simp

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
