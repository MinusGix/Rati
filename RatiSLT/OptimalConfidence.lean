/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceRegret

/-! # Bounds for the unconstrained Bayes rule at a free confidence level

Either the optimal rule meets the miss threshold and pays
for a neighborhood of alternatives, or it pays the endpoint
loss. Using different confidence levels for lower and upper
bounds permits matching rates.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W)
    {C : ℕ → ℝ} {r L s : ℝ}
open Real (rpow_nonneg rpow_pos_of_pos zero_rpow div_rpow exp_le_one_iff)
variable {π : Measure W} [IsProbabilityMeasure π] {l m : ℝ}
    (h : ConfidenceScale P D.endpoint K U R)
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hc : Tendsto C atTop atTop)
include h hv hc

theorem optimal_confidence_lower :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
      min (π.real {D.endpoint} * D.safe D.endpoint * exp (-U n))
        (b * (C n * laplaceScale l m (R n))) ≤
          (P n).optimalRisk π (D.regret (C n)) + D.blindTail π (C n / 2) := by
  obtain ⟨b, hb, hh⟩ := D.confidence_lower h hv hc
  refine ⟨b, hb, ?_⟩
  filter_upwards [hh] with n hn
  let d (y) : ProbDist Bool ℝ := ProbDist.dirac ((P n).posteriorAction π (D.regret (C n)) y)
  rw [← D.mixed_optimum (P n) π (C n)]
  rcases le_total (1 - (P n).uptake d D.endpoint) (exp (-U n)) with he|he
  · exact min_le_of_right_le (hn d he)
  refine min_le_of_left_le (le_add_of_le_of_nonneg ?_ (D.blindTail_nonneg _ _))
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg measureReal_nonneg D.safe_pos.le)).trans
    (D.missedEndpoint_le (P n) π d (C n))

theorem optimal_confidence_upper :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
      (P n).optimalRisk π (D.regret (C n)) ≤
        π.real {D.endpoint} * D.safe D.endpoint * exp (-U n) +
          b * (C n * laplaceScale l m (R n)) + D.blindTail π (C n) := by
  obtain ⟨f, b, hb, _, hh⟩ := D.confidence_upper h hv hc
  refine ⟨b, hb, ?_⟩
  filter_upwards [hh] with n hn
  exact ((P n).optimalRisk_le_mixed (π := π) (D.bounded (C n))
    (fun y => ProbDist.dirac (f n y))).trans hn

end PricedChoice

end Rati.SLT.LawFamily
