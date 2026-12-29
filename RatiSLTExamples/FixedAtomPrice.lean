/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.DesignMaximum
import RatiSLTExamples.TransitionCurve

/-! # A fixed positive atom recovers the critical price

Even when price leaves the transition window, the difference
between the scaled information radius and price divided by
the critical price tends to zero on the entire learnable range.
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

theorem fisherRatio_critical (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hc : ∀ᶠ n in atTop, 0 ≤ C n)
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => fisherRatio S p n (C n) - C n / criticalSwitch S n)
      atTop (𝓝 0) := by
  let k := p.val / (1 - p.val)
  have hk : 0 < k := div_pos hp (sub_pos.mpr hp')
  have ha := (ht.const_mul (2 * k)).sqrt
  rw [mul_zero, sqrt_zero] at ha
  have h₀ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ((critical_window hi hs).grows hs)
  have h₁ : Tendsto (fun n => fisherRatio S p n (C n) - (1 + C n) / criticalSwitch S n)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ha
    filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1), hc,
      ht.eventually (ge_mem_nhds hk)] with n hn hc' ht'
    have hb := zero_lt_one.trans hn
    have hq : 0 < resolutionCost (S.exposure n) (C n) := by unfold resolutionCost; positivity
    have hh := scaled_log_error hn hq ht' (resolution_to_fisher hb (S.fisher_lower n) hc')
    have he : (1 + C n) / criticalSwitch S n =
        (1 + C n) / √(S.contaminationFisher n) * √(log (S.exposure n)) := by
      rw [criticalSwitch, centerPrice, div_div_eq_mul_div]
      ring
    rw [sub_zero, Real.norm_eq_abs, he, fisherRatio, switchLog_design p hb hc',
      designOdds, mul_div_right_comm]
    exact hh
  have hh := h₁.add h₀
  rw [add_zero] at hh
  refine hh.congr fun n => ?_
  rw [add_div]
  ring

theorem fixed_radius_ratio (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hc : ∀ᶠ n in atTop, 0 ≤ C n)
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => radiusRatio S p n (C n) - C n / criticalSwitch S n)
      atTop (𝓝 0) := by
  have hu := ((hs.exposure.eventually (eventually_gt_atTop 0)).and hc).mono
    fun _ h => switchLog_root hp' le_rfl h.1 h.2
  have h₁ := scaled_radius_error hi hs (fun _ => p) hc hu ht
  have h₂ := fisherRatio_critical hi hs hp hp' hc ht
  simpa only [sub_add_sub_cancel, add_zero] using h₁.add h₂

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
