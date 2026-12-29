/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.RelativePrice

/-! # The universal limiting curve in units of the critical price

After multiplying regret by the critical price, every record
schedule in this class has the same limit at a given price
ratio, including at the onset of the larger loss.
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

def transitionCurve (p : unitInterval) (b : ℝ) :=
  2 * (1 - p.val) * b * max (1 - 1 / b) 0 ^ 2

theorem transition_limit (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (fun n => criticalSwitch S n * switchRisk S p n (C n))
      atTop (𝓝 (transitionCurve p b)) := by
  have h := (critical_window hi hs).of_ratio hs hb he
  have ht := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp hs.exposure)
  have ha := h.margin_limit hi hs hp hp' ht (relative_margin hi hs hb he)
  refine ((relative_unit hi hs p he).mul ha).congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1),
    (h.grows hs).eventually (eventually_ge_atTop 0)] with n hn hc
  have hu := fisherUnit_pos hp' (zero_lt_one.trans hn) hc
  have hl := log_pos hn
  simp only [Function.comp_apply]
  field_simp

theorem critical_limit (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b) :
    Tendsto (fun n => criticalSwitch S n * switchRisk S p n (b * criticalSwitch S n))
      atTop (𝓝 (transitionCurve p b)) := by
  refine transition_limit (C := fun n => b * criticalSwitch S n) hi hs hp hp' hb
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [((critical_window hi hs).grows hs).eventually (eventually_gt_atTop 0)]
    with n hn using (mul_div_cancel_right₀ _ hn.ne').symm

theorem transition_zero (p : unitInterval) (hb : 0 < b) (hb' : b ≤ 1) :
    transitionCurve p b = 0 := by
  have h : 1 ≤ 1 / b := (le_div_iff₀ hb).mpr (by simpa)
  rw [transitionCurve, max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0), mul_zero]

theorem transition_positive (hp : p.val < 1) (hb : 1 < b) :
    0 < transitionCurve p b := by
  have h := sub_pos.mpr hp
  have h₁ := zero_lt_one.trans hb
  have h₂ : 0 < 1 - 1 / b := sub_pos.mpr ((div_lt_iff₀ h₁).mpr (by simpa))
  unfold transitionCurve
  positivity

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
