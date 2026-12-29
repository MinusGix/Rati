/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OwnBaseline
import RatiSLTExamples.FixedPriorThreshold

/-! # A test under the pure upper population

Condition on the whole sequence of observed signs when computing
the posterior risk of predicting +1. Sampling those histories from
the pure upper population suffices to characterize integrated regret.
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
variable (S : Schedule) (ρ : ProbabilityMeasure Population)

/-- Expected loss of predicting +1 according to the posterior. -/
def posteriorPrice (C : ℕ → ℝ) (n : ℕ) (w : S.Retained n) :=
  C n * (S.pooledFamily n).posterior (ρ : Measure Population) (unitLoss true) w

def clippedPrice (C : ℕ → ℝ) (n : ℕ) :=
  (S.pooled n (point high)).expect (fun w => min 4 (posteriorPrice S ρ C n w))

/-- Divide by the risk of the same prior at the same price with no records.
The limit theorems ensure the denominator is eventually positive. -/
def ownRelative (n : ℕ) (c : ℝ) :=
  priorRelative S ρ n c / priorRelative S ρ 0 c

theorem posterior_test (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => priorRelative S ρ n (C n)) atTop (𝓝 0) ↔
      (ρ : Measure Population) {point high} = 0 ∨ ∀ ε > (0 : ℝ),
        Tendsto (fun n => (S.pooled n (point high)).chance
          (fun w => ε ≤ posteriorPrice S ρ C n w)) atTop (𝓝 0) := by
  rw [prior_limit_iff S ρ hc]
  exact prediction.learns_iff_posterior S.pooledFamily _ hc

theorem clippedPrice_eq (C : ℕ → ℝ) (n : ℕ) :
    clippedPrice S ρ C n =
      prediction.endpointRisk (S.pooledFamily n) (ρ : Measure Population) (C n) := by
  unfold PricedChoice.endpointRisk PricedChoice.clipped
  rw [prediction_stake]
  rfl

theorem posterior_limit (hc : Tendsto C atTop atTop)
    (hp : 0 < (ρ : Measure Population).real {point high}) (b : ℝ) :
    Tendsto (fun n => priorRelative S ρ n (C n)) atTop
      (𝓝 ((ρ : Measure Population).real {point high} * b)) ↔
    Tendsto (clippedPrice S ρ C) atTop (𝓝 (4 * b)) := by
  rw [show clippedPrice S ρ C = _ from funext (clippedPrice_eq S ρ C)]
  rw [← prediction.scaled_limit_iff S.pooledFamily (ρ : Measure Population) hc hp]
  simp_rw [prior_relative_eq]
  change _ ↔ Tendsto _ _ (𝓝 ((ρ : Measure Population).real {point high} * (4 * b)))
  rw [show (ρ : Measure Population).real {point high} * (4 * b) =
    (ρ : Measure Population).real {point high} * b * 4 by ring]
  constructor
  · intro hh
    refine (hh.mul (baseline_limit hc)).congr' ?_
    filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ (baseline_pos hn).ne'
  intro hh
  have ht := hh.div (baseline_limit hc) (by norm_num)
  rw [mul_div_cancel_right₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at ht
  exact ht

theorem prior_baseline_limit (hc : Tendsto C atTop atTop)
    (h : (ρ : Measure Population).real {point high} < 1) :
    Tendsto (fun n => priorRelative S ρ 0 (C n)) atTop
      (𝓝 ((ρ : Measure Population).real {point high})) := by
  have he (μ : Population) : S.pooled 0 μ = S.pooled 0 prediction.endpoint := by
    ext w
    simp [Schedule.pooled, accumulated, ProbDist.pi_apply]
  have ht := (prediction.blind_limit (ρ : Measure Population)
    (S.pooledFamily 0) he hc h).div (baseline_limit hc) (by norm_num)
  rw [prediction_stake, mul_div_cancel_right₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at ht
  simp_rw [prior_relative_eq]
  exact ht

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
