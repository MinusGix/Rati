/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PosteriorPredictor

/-! # The worst-regret curve under calibrated prior odds

In the critical regime the effective location is the price
ratio times the square root of twice the training exponent.
This gives a limit for the maximum over the entire segment.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {n : ℕ} {C : ℕ → ℝ} {b d : ℝ}

theorem ratio_resolution (hi : BoundedInfo S) (hs : Pooled S 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) := by
  have ht := ((critical_window hi hs).of_ratio hs hb he).grows hs
  exact bounded_ratio_cost hi hs (ht.eventually (eventually_ge_atTop 0))
    (by positivity : 0 < b + 1) (he.eventually (ge_mem_nhds (by linarith)))

theorem tuned_ratio (hn : 1 < S.exposure n) (hc : 0 ≤ C n) (hd : 0 ≤ d) :
    fisherRatio S (tuning S C d n) n (C n) = (1 + C n) / criticalSwitch S n * √(2 * d) := by
  rw [fisherRatio, tuning, tuned_log hn hc hd, ← mul_assoc, Real.sqrt_mul (by positivity),
    criticalSwitch, centerPrice, div_div_eq_mul_div]
  ring

theorem calibrated_maximum (hi : BoundedInfo S) (hs : Pooled S 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) (hd : 0 ≤ d) :
    Tendsto (mixedMaximum S C (calibrated S C d)) atTop (𝓝 (excessCost (b * √(2 * d)))) := by
  have ht := ((critical_window hi hs).of_ratio hs hb he).grows hs
  have hc := ht.eventually (eventually_ge_atTop 2)
  have hn := hs.exposure.eventually (eventually_gt_atTop 1)
  have hu : ∀ᶠ n in atTop, switchLog (tuning S C d n) (S.exposure n) (C n) ≤
      1 * √(S.exposure n) := by
    filter_upwards [hc, hn, log_below_root hs d] with n hc' hn' h
    rw [tuning, tuned_log hn' (zero_le_two.trans hc') hd, one_mul]
    exact h
  have h₁ := maximum_fisher hi hs (tuning S C d) (.of_forall fun _ =>
    tunedMass_lt _ _ _) hc hu (ratio_resolution hi hs hb he)
  have hl : Continuous excessCost := by unfold excessCost; fun_prop
  have h₂ := (hl.continuousAt.tendsto.comp ((relative_one_add hi hs he).mul_const
    (√(2 * d)))).sqrt
  have h := (h₁.add h₂).pow 2
  rw [zero_add, sq_sqrt (excessCost_nonneg _)] at h
  refine h.congr' ?_
  filter_upwards [hc, hn] with n hc' hn'
  have h₀ := zero_le_two.trans hc'
  rw [Function.comp_apply, tuned_ratio hn' h₀ hd, sub_add_cancel, calibrated,
    posterior_mixed_maximum S _ h₀]
  exact sq_sqrt (segmentMaximum_nonneg S n h₀ _)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
