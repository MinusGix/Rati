/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointLearning
import RatiSLTExamples.PriceGain

/-! # Squared prediction loss at a pure population

Encode the prediction problem as a priced choice. The loss for
predicting +1 is zero only at the pure upper endpoint and bounded
above by twice the displacement of the mean.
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

def unitLoss (b : Bool) := populationMean (fun x : Signal => (x.val - sign b) ^ 2)

theorem unitLoss_nonneg (b : Bool) (μ : Population) : 0 ≤ unitLoss b μ :=
  integral_nonneg fun _ => sq_nonneg _

theorem unitLoss_point (b : Bool) (x : Signal) :
    unitLoss b (point x) = (x.val - sign b) ^ 2 := integral_dirac _ _

theorem unitLoss_zero (μ : Population) : unitLoss true μ = 0 ↔ μ = point high := by
  constructor
  · intro h
    have hi : Integrable (fun x : Signal => (x.val - sign true) ^ 2) (μ : Measure Signal) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h
    have ha : (id : Signal → Signal) =ᵐ[(μ : Measure Signal)] fun _ => high := by
      filter_upwards [he] with x hx
      change (x.val - sign true) ^ 2 = 0 at hx
      exact Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
    apply ProbabilityMeasure.toMeasure_injective
    have hh := Measure.map_congr (mβ := inferInstance) ha
    rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hh
    exact hh
  rintro rfl
  norm_num [unitLoss_point, high, sign]

def prediction : PricedChoice Population where
  endpoint := point high
  safe := unitLoss false
  costly := unitLoss true
  safe_continuous := continuous_populationMean (by fun_prop)
  costly_continuous := continuous_populationMean (by fun_prop)
  safe_nonneg := unitLoss_nonneg _
  costly_nonneg := unitLoss_nonneg _
  safe_pos := by norm_num [unitLoss_point, high, sign]
  zero_iff := unitLoss_zero

theorem prediction_affine : (mixtures Signal).Affine prediction.costly :=
  affine_mean (f := fun x : Signal => (x.val - sign true) ^ 2) fun _ =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

@[simp] theorem prediction_reward (c : ℝ) : prediction.reward c = utility c := by
  funext μ b
  rw [utility_eq, integral_const_mul]
  cases b <;> simp [PricedChoice.reward, prediction, price, unitLoss, populationMean]

theorem unitLoss_moments (μ : Population) (b : Bool) :
    unitLoss b μ = 1 + moment 2 μ - 2 * sign b * moment 1 μ := by
  have he := utility_moments 1 μ b
  rw [← prediction_reward] at he
  cases b <;> simp [PricedChoice.reward, prediction, price] at he <;> linarith only [he]

theorem prediction_bound :
    ∃ L > (0 : ℝ), ∀ μ, prediction.costly μ ≤ L * (1 - moment 1 μ) := by
  refine ⟨2, two_pos, fun μ => ?_⟩
  change unitLoss true μ ≤ _
  norm_num [unitLoss_moments, sign]
  linarith only [(moment_two_mem μ).2]

@[simp] theorem prediction_stake : prediction.safe prediction.endpoint = 4 := by
  norm_num [prediction, unitLoss_point, high, sign]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
