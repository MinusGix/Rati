/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.TransitionCurve

/-! # Converting to prices set from exposure alone

An efficiency limit now rescales both axes of the curve.
This enables a direct comparison of different allocations
when price and exposure are held fixed.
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

theorem critical_ratio (hs : Pooled S 1) (hr : 0 < r)
    (he : S.contaminationFisher ~[atTop] fun n => r * S.exposure n) :
    Tendsto (fun n => criticalSwitch S n / windowScale (S.exposure n)) atTop (𝓝 (√r)) := by
  refine (fisher_ratio hs hr he).sqrt.congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
  have hl := log_pos hn
  have ht := zero_lt_one.trans hn
  have hj := (show 0 ≤ 4 * S.exposure n by positivity).trans (S.fisher_lower n)
  rw [sqrt_div hj, criticalSwitch, centerPrice, windowScale]
  field_simp

theorem exposure_limit (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b) (hr : 0 < r)
    (he : S.contaminationFisher ~[atTop] fun n => r * S.exposure n)
    (hc : Tendsto (fun n => C n / windowScale (S.exposure n)) atTop (𝓝 b)) :
    Tendsto (fun n => windowScale (S.exposure n) * switchRisk S p n (C n))
      atTop (𝓝 (transitionCurve p (b / √r) / √r)) := by
  have ht := critical_ratio hs hr he
  have h := sqrt_pos.mpr hr
  have hw := (windowScale_grows.comp hs.exposure).eventually (eventually_gt_atTop 0)
  have hd : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 (b / √r)) := by
    refine (hc.div ht h.ne').congr' ?_
    filter_upwards [hw] with n hn
    rw [Pi.div_apply]
    change 0 < windowScale (S.exposure n) at hn
    field_simp
  refine ((transition_limit hi hs hp hp' (div_pos hb h) hd).div ht h.ne').congr' ?_
  filter_upwards [((critical_window hi hs).grows hs).eventually (eventually_gt_atTop 0)]
    with n hn
  rw [Pi.div_apply]
  field_simp

theorem exposure_price_limit (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b) (hr : 0 < r)
    (he : S.contaminationFisher ~[atTop] fun n => r * S.exposure n) :
    Tendsto (fun n => windowScale (S.exposure n) *
      bestRisk S (equalMeanPrior p uniformWeight 0) (exposurePrice S b) n)
      atTop (𝓝 (transitionCurve p (b / √r) / √r)) := by
  refine exposure_limit (C := exposurePrice S b) hi hs hp hp' hb hr he
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
  exact (mul_div_cancel_right₀ _ (windowScale_pos hn).ne').symm

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
