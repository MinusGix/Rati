/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ActionErrorRate
import RatiSLT.ScaledStake
import RatiSLTExamples.FisherDisplacement

/-! # Worst loss and the displacement of the decision

When the price of one statistical resolution vanishes,
the square root of worst regret tracks the square root of
the cost of the shift. This conclusion allows both terms
to diverge.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}
variable {K d q : ℝ}

theorem scaledError_zero (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (P n).val < 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (he : ∀ᶠ n in atTop, Switch.divergence (contaminationLaw S n) (priceRadius S (P n) n (C n)) =
      switchLog (P n) (S.exposure n) (C n))
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => scaledError S (P n) n (C n)) atTop (𝓝 0) := by
  obtain ⟨a, ha, h⟩ := actionError_upper hi
  have hh := ht.const_mul (4 * a)
  rw [mul_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [hc] with n hc'
    have := zero_le_two.trans hc'
    exact mul_nonneg (by positivity) (actionError_nonneg hi _ _ hc')
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc, he, hp]
    with n hn hc' he' hp'
  have := zero_le_two.trans hc'
  have hu := (h n hn _ hp' _ hc' he').trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
  exact (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 4 * (1 + C n))).trans_eq (by unfold resolutionCost; ring)

theorem maximum_displacement (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (P n).val < 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (he : ∀ᶠ n in atTop, Switch.divergence (contaminationLaw S n) (priceRadius S (P n) n (C n)) =
      switchLog (P n) (S.exposure n) (C n))
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => √(posteriorMaximum S (P n) n (C n)) -
      √(populationShift S (P n) n (C n))) atTop (𝓝 0) := by
  have hh := (scaledError_zero hi hs P hp hc he ht).sqrt.const_mul 3
  rw [sqrt_zero, mul_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc, hp] with n hn hc' hp'
  have h := zero_le_two.trans hc'
  rw [sub_zero, Real.norm_eq_abs]
  exact root_displacement (segmentMaximum_nonneg _ _ h _) (populationShift_nonneg _ _ _ h)
    (mul_nonneg (by positivity) (actionError_nonneg hi _ _ hc'))
    (posteriorMaximum_bound hi hp' hn hc')

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
