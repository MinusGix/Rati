/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CutoffPrior
import RatiSLT.BelowSwitch
import RatiSLTExamples.UniformFloor

/-! # One posterior controls the average risk under every weight

Neither the training rule nor the comparison constant uses
the evaluation weight. The bounds apply to a point mass
and to an entirely continuous evaluation prior as well.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {n : ℕ} {C : ℕ → ℝ} {k L : ℝ}

theorem cutoff_parts (hi : BoundedInfo S)
    (h : Geometry (contaminationLaw S n) (S.exposure n) k L)
    (hk : 0 < k) (hl : 0 < L) (hn : 0 < S.exposure n) (hc : 2 ≤ C n)
    (p : unitInterval) :
    predictionRisk S (equalMeanPrior p uniformWeight 0) C (cutoffRule S C) n ≤
      4 * ((upperFactor k L + 1) * (p.val * exp (-switchKL S n (C n))) +
        upperFactor k L * ((1 - p.val) * switchScale (S.exposure n) (C n))) := by
  have hc' := zero_le_two.trans hc
  have hp := cutoffMass_lt S n (C n)
  have hw : 0 < switchPoint (C n) := by unfold switchPoint; positivity
  have hx := priceRadius_spec hi (cutoffMass S n (C n)) n hc'
  obtain ⟨he, hg⟩ := h.below_parts (posterior_optimal hp hn hc') hn hk hl
    (switchLog_nonneg _ hn.le hc') hx (by rw [cutoff_radius hi hn hc])
    hw (switch_third hc)
  rw [cutoff_log hi hn hc] at he
  rw [cutoffRule, posterior_parts S _ hn hc', ← switchUnit_min p hn hc']
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact (mul_le_mul_of_nonneg_left he p.property.1).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hg (switchUnit_nonneg p hn.le hc')).trans_eq (by
    unfold switchDistance
    ring)

theorem cutoff_average (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ C : ℕ → ℝ, 2 ≤ C n → ∀ p : unitInterval,
      predictionRisk S (equalMeanPrior p uniformWeight 0) C (cutoffRule S C) n ≤
        K * uniformProxy S p n (C n) := by
  obtain ⟨k, hk, L, hl, h⟩ := contamination_geometry hi
  have hm := upperFactor_pos k L
  refine ⟨4 * (upperFactor k L + 1 + upperFactor k L), by positivity,
    fun n hn C hc p => (cutoff_parts hi (h n) hk hl hn hc p).trans ?_⟩
  rw [mul_assoc 4, add_mul (upperFactor k L + 1) (upperFactor k L)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity : 0 ≤ upperFactor k L + 1))
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le)) (by norm_num)

theorem cutoff_proxy (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    varyingRisk S P C (cutoffRule S C) =O[atTop]
      fun n => uniformProxy S (P n) n (C n) := by
  obtain ⟨K, _, h⟩ := cutoff_average hi
  refine IsBigO.of_bound K ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc] with n hn hc'
  rw [Real.norm_of_nonneg (uniformProxy_nonneg _ hn (zero_le_two.trans hc')),
    Real.norm_of_nonneg (show 0 ≤ varyingRisk S P C _ n from average_nonneg _ _ _ _ _)]
  exact h n hn C hc' _

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
