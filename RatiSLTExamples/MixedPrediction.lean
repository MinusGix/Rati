/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionObstruction
import RatiSLTExamples.PredictionBudget
import RatiSLTExamples.ConditionalPrediction

/-! # Evaluating arbitrary randomized sign predictors

The same policy is evaluated under a fixed prior and on
each possible contamination fraction. It may randomize
after observing the full record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}

def pointRisk (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) (v : unitInterval) :=
  (S.pooled n (equalMeanPath 0 v)).expect fun y =>
    mixedLoss (prediction.regret (C n)) (equalMeanPath 0 v) (f n y)

def mixedMaximum (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :=
  ⨆ v, pointRisk S C f n v

def lowProbability (S : Schedule) (f : Predictor S) (n : ℕ) (v : unitInterval) :=
  (contaminationLaw S n v).expect fun y => 1 - f n y true

theorem lowProbability_eq (f : Predictor S) (n : ℕ) (v : unitInterval) :
    lowProbability S f n v = 1 - (S.pooledFamily n).uptake (f n) (equalMeanPath 0 v) := by
  rw [lowProbability, ProbDist.expect_sub, ProbDist.expect_const]
  rfl

theorem lowProbability_mem (f : Predictor S) (n : ℕ) (v : unitInterval) :
    lowProbability S f n v ∈ Icc (0 : ℝ) 1 := by
  rw [lowProbability_eq]
  have h := (S.pooledFamily n).uptake_mem (f n) (equalMeanPath 0 v)
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem pointRisk_eq (f : Predictor S) (n : ℕ) (C : ℕ → ℝ) (v : unitInterval) :
    pointRisk S C f n v = 4 * (max (location (C n) v - 1) 0 +
      (1 - location (C n) v) * lowProbability S f n v) := by
  obtain ⟨hs, hc⟩ := contamination_costs v
  refine (prediction.state_risk (S.pooledFamily n) (f n) (C n) (equalMeanPath 0 v)).trans ?_
  rw [prediction.safe_regret, hs, hc, lowProbability_eq]
  rcases le_total (location (C n) v) 1 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    unfold location at h ⊢
    rw [max_eq_left (by linarith)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h)]
  unfold location at h ⊢
  rw [max_eq_right (by linarith)]
  ring

theorem pointRisk_le (f : Predictor S) (n : ℕ) (C : ℕ → ℝ) (v : unitInterval) :
    pointRisk S C f n v ≤ mixedMaximum S C f n := by
  obtain ⟨K, _, hk⟩ := (prediction.bounded (C n)).mixed.bound
  refine le_ciSup (f := pointRisk S C f n) ?_ v
  refine ⟨K, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ((S.pooled n (equalMeanPath 0 x)).expect_mono fun _ => hk _ _).trans_eq
    (ProbDist.expect_const _ _)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
