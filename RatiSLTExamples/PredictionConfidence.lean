/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceLearning
import RatiSLT.ExposureConfidence
import RatiSLTExamples.PredictionBudget

/-! # A price threshold at any moderate confidence level

A target miss probability exp(-U) replaces the exposure B by B/U.
All records of the sign experiment are available to the predictor.
One deterministic rule works for all the qualifying prices and priors.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {ρ : ProbabilityMeasure Population}
open SingularLearningTheory Real
variable {p z t : unitInterval} {δ : ℝ}
variable {l q κ : ℝ}

def ConfidentLearning (S : Schedule) (ρ : ProbabilityMeasure Population) (C U : ℕ → ℝ) :=
  ∃ d : Predictor S, Confident S.pooledFamily (point high) U d ∧
    Tendsto (predictionRisk S ρ C d) atTop (𝓝 0)

def confidencePrecision (S : Schedule) (U : ℕ → ℝ) (n : ℕ) := √(S.exposure n / U n)

theorem sign_confidence (hi : BoundedInfo S) (hu : Tendsto U atTop atTop)
    (hr : Tendsto (fun n => S.exposure n / U n) atTop atTop) :
    ConfidenceScale S.pooledFamily (point high) meanGap U (confidencePrecision S U) := by
  refine hi.confidence_scale hu (tendsto_sqrt_atTop.comp hr) ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
  rw [confidencePrecision, sq_sqrt (div_nonneg (S.exposure_nonneg _) hn.le),
    mul_div_cancel₀ _ hn.ne']

theorem confidence_volume_iff (hi : BoundedInfo S)
    (hv : PredictionVolume ρ l q) (hc : Tendsto C atTop atTop)
    (hu : Tendsto U atTop atTop) (hr : Tendsto (fun n => S.exposure n / U n) atTop atTop) :
    ConfidentLearning S ρ C U ↔
      Tendsto (fun n => C n * laplaceScale l q (confidencePrecision S U n)) atTop (𝓝 0) :=
  prediction.confidence_iff (sign_confidence hi hu hr) hv hc

theorem common_confident_predictor (hi : BoundedInfo S) (hu : Tendsto U atTop atTop)
    (hr : Tendsto (fun n => S.exposure n / U n) atTop atTop) :
    ∃ f : ∀ n, S.Retained n → Bool,
      Confident S.pooledFamily (point high) U (fun n y => ProbDist.dirac (f n y)) ∧
      ∀ (σ : ProbabilityMeasure Population) (l q : ℝ) (C : ℕ → ℝ),
        PredictionVolume σ l q → Tendsto C atTop atTop → ConfidentLearning S σ C U →
        Tendsto (predictionRisk S σ C (fun n y => ProbDist.dirac (f n y))) atTop (𝓝 0) := by
  obtain ⟨f, hf, hh⟩ := prediction.confidence_rule (sign_confidence hi hu hr)
  exact ⟨f, hf, fun σ l q C hv hc ht =>
    (hh (σ : Measure Population) l q C hv hc).mpr ((confidence_volume_iff hi hv hc hu hr).mp ht)⟩

theorem confidence_precision_power (h : 0 ≤ U n) (z : unitInterval) :
    laplaceScale (2 + z.val) 1 (confidencePrecision S U n) =
      ((S.exposure n / U n) ^ (1 + z.val / 2))⁻¹ := by
  rw [confidencePrecision, laplaceScale, sub_self, rpow_zero, mul_one, rpow_neg (sqrt_nonneg _),
    sqrt_eq_rpow, ← rpow_mul (div_nonneg (S.exposure_nonneg _) h),
    show (1 / 2 : ℝ) * (2 + z.val) = 1 + z.val / 2 by ring]

theorem uniform_confidence_iff (hi : BoundedInfo S) (hp : p.val < 1) (z : unitInterval)
    (hc : Tendsto C atTop atTop) (hu : Tendsto U atTop atTop)
    (hr : Tendsto (fun n => S.exposure n / U n) atTop atTop) :
    ConfidentLearning S (equalMeanPrior p uniformWeight z) C U ↔
      Tendsto (fun n => C n / (S.exposure n / U n) ^ (1 + z.val / 2)) atTop (𝓝 0) := by
  rw [confidence_volume_iff hi (uniform_volume hp z) hc hu hr]
  apply tendsto_congr'
  filter_upwards [hu.eventually (eventually_ge_atTop 0)] with n hn
  rw [div_eq_mul_inv (C n), confidence_precision_power hn]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
