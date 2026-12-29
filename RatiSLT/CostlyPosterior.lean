/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointApproximation
import Rati.Learning.ClippedExpectation

/-! # An exact posterior criterion at a fixed prior

For a positive atom, test convergence under the endpoint data law.
Above the clipping level even a large overestimate gives no
additional loss of value.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] (P : ∀ n, LawFamily W (Y n))
    (π : Measure W) [IsProbabilityMeasure π] {C : ℕ → ℝ}

/-- The posterior expected loss of choosing the expensive action. -/
def posteriorCost (C : ℕ → ℝ) (n : ℕ) (y : Y n) :=
  C n * (P n).posterior π D.costly y

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]
  [IsProbabilityMeasure π] in
theorem posteriorCost_nonneg (hc : Tendsto C atTop atTop) :
    ∀ᶠ n in atTop, ∀ y, 0 ≤ D.posteriorCost P π C n y := by
  filter_upwards [hc.eventually (eventually_ge_atTop 0)] with n hn y
  exact mul_nonneg hn ((P n).posterior_nonnegative π D.costly_nonneg y)

theorem learns_iff_posterior (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n))) atTop (𝓝 0) ↔
      π {D.endpoint} = 0 ∨ ∀ ε > (0 : ℝ),
        Tendsto (fun n => ((P n).law D.endpoint).chance
          (fun y => ε ≤ D.posteriorCost P π C n y)) atTop (𝓝 0) := by
  by_cases h : π {D.endpoint} = 0
  · exact iff_of_true (D.of_no_atom π P hc h) (Or.inl h)
  have hp := ENNReal.toReal_pos h (measure_ne_top π _)
  have ht := D.scaled_limit_iff P π hc hp 0
  rw [mul_zero] at ht
  rw [or_iff_right h, ht]
  exact ProbDist.clipped_zero_iff (Q := fun n => (P n).law D.endpoint) D.safe_pos
    (D.posteriorCost_nonneg P π hc)

theorem ceiling_iff_posterior (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n))) atTop
      (𝓝 (π.real {D.endpoint} * D.safe D.endpoint)) ↔
      π {D.endpoint} = 0 ∨ ∀ ε > (0 : ℝ),
        Tendsto (fun n => ((P n).law D.endpoint).chance
          (fun y => D.posteriorCost P π C n y ≤ D.safe D.endpoint - ε)) atTop (𝓝 0) := by
  by_cases h : π {D.endpoint} = 0
  · rw [Measure.real, h, ENNReal.toReal_zero, zero_mul]
    exact iff_of_true (D.of_no_atom π P hc h) (Or.inl rfl)
  have hp := ENNReal.toReal_pos h (measure_ne_top π _)
  rw [or_iff_right h, D.scaled_limit_iff P π hc hp]
  exact ProbDist.clipped_cap_iff (Q := fun n => (P n).law D.endpoint) D.safe_pos
    (D.posteriorCost_nonneg P π hc)

end PricedChoice

end Rati.SLT.LawFamily
