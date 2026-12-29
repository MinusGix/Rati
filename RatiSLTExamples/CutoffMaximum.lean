/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CutoffPrior
import RatiSLTExamples.MixedMinimax

/-! # The cutoff prior attains the minimax order

One rule competes with every randomized rule, with a
constant uniform in price and sample size. When any rule
succeeds uniformly, this one does too.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {C : ℕ → ℝ}

theorem cutoff_upper (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ C : ℕ → ℝ, 2 ≤ C n →
      mixedMaximum S C (cutoffRule S C) n ≤ K * segmentRate (S.exposure n) (C n) := by
  obtain ⟨b, hb, hh⟩ := actionError_upper hi
  refine ⟨4 * b, by positivity, fun n hn C hc => ?_⟩
  have hc' := zero_le_two.trans hc
  have hp := cutoffMass_lt S n (C n)
  have hu := (posterior_at_effective hi hp hn hc).trans
    (hh n hn _ hp _ hc (cutoff_divergence hi hn hc))
  rw [cutoff_effective hi hn hc] at hu
  rw [cutoffRule, posterior_mixed_maximum S _ hc', segmentRate_eq _ hc',
    posteriorMaximum, segmentMaximum]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 * (1 + C n))).trans_eq (by ring)

theorem cutoff_competitive (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (C : ℕ → ℝ), 2 ≤ C n → ∀ f : Predictor S,
      mixedMaximum S C (cutoffRule S C) n ≤ K * mixedMaximum S C f n := by
  obtain ⟨a, ha, hl⟩ := mixed_minimax hi
  obtain ⟨b, hb, hu⟩ := cutoff_upper hi
  refine ⟨b / a, by positivity, fun n hn C hc f => (hu n hn _ hc).trans ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left (hl n hn C hc f) hb.le]

theorem cutoff_zero_iff (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    Tendsto (mixedMaximum S C (cutoffRule S C)) atTop (𝓝 0) ↔
      Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) := by
  refine ⟨resolution_necessary hi hs hc, fun ht => ?_⟩
  obtain ⟨K, hk, h⟩ := cutoff_upper hi
  have hh := ht.const_mul K
  rw [mul_zero] at hh
  refine squeeze_zero' (.of_forall fun n => mixedMaximum_nonneg _ _ _ n) ?_ hh
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc] with n hn hc'
  exact (h n hn C hc').trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
