/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchRegular

/-! # Prices below the square-root boundary

For every fixed atom mass below one, an interior switch costs
order C/B. These prices include all powers below one half.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule} {C : ℕ → ℝ} {p : unitInterval} {δ : ℝ}

theorem slow_switch_rate (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val < 1)
    (hc : Tendsto C atTop atTop)
    (h : Tendsto (fun n => C n ^ 2 * log (S.exposure n) / S.exposure n) atTop (𝓝 0)) :
    bestRisk S (equalMeanPrior p uniformWeight 0) C =Θ[atTop] fun n => C n / S.exposure n := by
  obtain ⟨k, hk, hu⟩ := slow_switch_region hi hs
  exact hu p hp _ (hc.eventually (eventually_ge_atTop 2))
    (h.eventually (ge_mem_nhds hk))

theorem slow_switch_power (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val < 1)
    (hd : 0 < δ) (hu : δ < 1 / 2) :
    bestRisk S (equalMeanPrior p uniformWeight 0) (fun n => S.exposure n ^ δ)
      =Θ[atTop] fun n => S.exposure n ^ (δ - 1) := by
  have hm := hs.exposure.eventually (eventually_gt_atTop 0)
  have he : Tendsto (fun n => (S.exposure n ^ δ) ^ 2 * log (S.exposure n) / S.exposure n)
      atTop (𝓝 0) := by
    have h := isLittleO_log_rpow_rpow_atTop 1 (by linarith : 0 < 1 - (δ + δ))
    refine (h.tendsto_div_nhds_zero.comp hs.exposure).congr' ?_
    filter_upwards [hm] with n hn
    rw [Function.comp_apply, rpow_one, rpow_sub hn, rpow_one, rpow_add hn, sq]
    field_simp
  refine (slow_switch_rate hi hs hp ((tendsto_rpow_atTop hd).comp hs.exposure)
    he).trans_eventuallyEq ?_
  filter_upwards [hm] with n hn
  rw [Function.comp_apply, rpow_sub hn, rpow_one]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
