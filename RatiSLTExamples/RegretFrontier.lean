/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriorMismatch
import RatiSLTExamples.RegretObstruction
import RatiSLTExamples.CalibratedMaximum

/-! # The attainable average and worst regret pairs

The upper bound applies to every randomized predictor.
A deterministic posterior rule realizes each boundary
point, simultaneously for all fixed evaluation weights.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {p : unitInterval} {C : ℕ → ℝ} {d b w α : ℝ}

theorem calibrated_decay (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (hr : ∀ᶠ n in atTop, resolutionCost (S.exposure n) (C n) ≤ 1)
    (hd : 0 ≤ d) (p : unitInterval) :
    PowerDecay S.exposure (predictionRisk S (equalMeanPrior p uniformWeight 0)
      C (calibrated S C d)) (min (1 / 2) d) := by
  obtain ⟨k, hk, L, hl, h⟩ := contamination_geometry hi
  have he := ((PowerDecay.log_factor hs.exposure d).weaken (min_le_right (1 / 2) d)).add
    ((PowerDecay.log_root hs.exposure).weaken (min_le_left (1 / 2) d))
  refine he.smaller (K := 4 * partBound k L d) (hs.exposure.eventually
    (eventually_gt_atTop 0)) (.of_forall fun n => ?_) ?_
  · rw [calibrated, posterior_average]
    exact (S.pooledFamily n).policyRisk_nonneg (prediction.bounded _).nonneg _
  filter_upwards [hc, hr, hs.exposure.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hs.exposure).eventually (eventually_ge_atTop 1)]
    with n hc' hr' hn hg
  exact calibrated_bound (h n) hk hl hn hg hc' hr' hd p

theorem budget_exact (hb : 0 < b) (hw : 0 ≤ w) :
    excessCost (b * √(2 * budgetExponent b w)) = w := by
  have h : 0 ≤ 1 + w / 4 := by positivity
  rw [excessCost, budgetExponent, mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num),
    sqrt_sq (div_nonneg h hb.le), mul_div_cancel₀ _ hb.ne', add_sub_cancel_left,
    max_eq_left (by positivity)]
  ring

theorem frontier_attained (hi : BoundedInfo S) (hs : Pooled S 1)
    (hb : 0 < b) (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b))
    (hw : 0 ≤ w) :
    let g := calibrated S C (budgetExponent b w)
    Tendsto (mixedMaximum S C g) atTop (𝓝 w) ∧ ∀ p, PowerDecay S.exposure
      (predictionRisk S (equalMeanPrior p uniformWeight 0) C g) (frontier b w) := by
  have hd := (budgetExponent_pos hb hw).le
  have ht := ((critical_window hi hs).of_ratio hs hb he).grows hs
  refine ⟨?_, calibrated_decay hi hs (ht.eventually (eventually_ge_atTop 2))
    ((ratio_resolution hi hs hb he).eventually (ge_mem_nhds zero_lt_one)) hd⟩
  simpa only [budget_exact hb hw] using calibrated_maximum hi hs hb he hd

theorem regret_frontier (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1)
    (hb : 0 < b) (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b))
    (hw : 0 ≤ w) :
    (∃ f : Predictor S, PowerDecay S.exposure
      (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) α ∧
      LossBudget (mixedMaximum S C f) w) ↔ α ≤ frontier b w := by
  constructor
  · rintro ⟨f, hr, hm⟩
    exact frontier_upper hi hs hp hp' hb he hw hr hm
  intro ha
  obtain ⟨ht, hr⟩ := frontier_attained hi hs hb he hw
  exact ⟨_, (hr p).weaken ha, .of_limit ht⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
