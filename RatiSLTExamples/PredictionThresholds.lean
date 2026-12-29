/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BoundaryPrice
import RatiSLTExamples.PredictionMerging

/-! # The value of knowing the prior in sign prediction

For arbitrary populations the boundary between the two
quantifier orders occurs at square root exposure. The
lower bound uses only contamination by the opposite sign.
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

theorem prediction_power_bound (μ : Population) :
    prediction.costly μ ≤ 2 * meanGap μ ^ (1 : ℝ) := by
  rw [rpow_one]
  exact (costly_range μ).2

theorem prediction_power_floor : prediction.PowerFloor meanGap 1 := by
  refine ⟨2, two_pos, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with r hr
  let u : unitInterval := ⟨r / 2, (half_pos hr.1).le, by linarith only [hr.2]⟩
  refine ⟨equalMeanPath 0 u, ?_, ?_⟩
  · rw [meanGap_path]
    change 2 * (r / 2) ≤ r
    linarith
  change 2 * r ^ (1 : ℝ) ≤ unitLoss true (equalMeanPath 0 u)
  rw [cost_path]
  norm_num [u]
  linarith

variable (hi : BoundedInfo S) (hs : Pooled S 1)
include hi hs

theorem individual_price_iff (hc : Tendsto C atTop atTop) :
    EveryPrior S C ↔ IsBoundedUnder (· ≤ ·) atTop
      (fun n => C n / √(S.exposure n)) := by
  unfold EveryPrior
  simp_rw [prior_limit_iff S _ hc]
  simpa only [rpow_one] using prediction.individual_power_iff (hi.endpoint_scale hs)
    one_pos prediction_power_floor two_pos prediction_power_bound hc

theorem common_price_iff (hc : Tendsto C atTop atTop) :
    (∃ d : Predictor S, ∀ ρ, Tendsto (predictionRisk S ρ C d) atTop (𝓝 0)) ↔
      Tendsto (fun n => C n / √(S.exposure n)) atTop (𝓝 0) := by
  have h := prediction.common_power_iff (hi.endpoint_scale hs) one_pos prediction_power_floor
      two_pos prediction_power_bound hc (hi.endpoint_contiguous hs)
  simp only [rpow_one] at h
  exact h

/-- The same price, data and allowed rules in both clauses. -/
theorem boundary_prediction (hp : a ∈ Ioo (0 : ℝ) 1) :
    let C := fun n => √(S.exposure n)
    (∀ ρ : ℕ → ProbabilityMeasure Population,
      ∃ d : Predictor S, ∀ j, Tendsto (predictionRisk S (ρ j) C d) atTop (𝓝 0)) ∧
    ∀ q : ℕ → Predictor S, ∃ ρ : ProbabilityMeasure Population,
      (ρ : Measure Population).real {point high} = a ∧
      ∀ j, ¬ Tendsto (predictionRisk S ρ C (q j)) atTop (𝓝 0) := by
  have h := prediction.boundary_price (hi.endpoint_scale hs) (hi.endpoint_contiguous hs)
    prediction_power_floor one_pos two_pos prediction_power_bound hp
  simp only [rpow_one] at h
  exact h

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
