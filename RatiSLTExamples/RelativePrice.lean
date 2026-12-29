/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchEquivalent

/-! # Measuring price relative to the critical price

This coordinate removes the dependence of the limiting
regret curve on the efficiency of the record design.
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

theorem InWindow.of_ratio (h : InWindow S X) (hs : Pooled S 1)
    (hb : 0 < b) (he : Tendsto (fun n => C n / X n) atTop (𝓝 b)) : InWindow S C := by
  have hx := (h.grows hs).eventually (eventually_gt_atTop 0)
  obtain ⟨u, hu, v, hv, hh⟩ := h
  refine ⟨b / 2 * u, by positivity, 2 * b * v, by positivity, ?_⟩
  filter_upwards [hh, hx, he.eventually (le_mem_nhds (show b / 2 < b by linarith)),
    he.eventually (ge_mem_nhds (show b < 2 * b by linarith))] with n hn hx' h₁ h₂
  rw [mul_assoc, mul_assoc (2 * b)]
  exact ⟨(mul_le_mul_of_nonneg_left hn.1 (by positivity)).trans ((le_div_iff₀ hx').mp h₁),
    ((div_le_iff₀ hx').mp h₂).trans (mul_le_mul_of_nonneg_left hn.2 (by positivity))⟩

theorem relative_margin (hi : BoundedInfo S) (hs : Pooled S 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (fun n => priceMargin S n (C n) / √(log (S.exposure n)))
      atTop (𝓝 (1 - 1 / b)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div he hb.ne')
  have hh := (critical_window hi hs).of_ratio hs hb he
  refine h.congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1),
    (hh.grows hs).eventually (eventually_gt_atTop 0)] with n hn hc
  have hl := log_pos hn
  rw [Pi.div_apply]
  unfold priceMargin criticalSwitch centerPrice
  field_simp

theorem relative_unit (hi : BoundedInfo S) (hs : Pooled S 1) (p : unitInterval)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (fun n => fisherUnit S p n (C n) * √(log (S.exposure n)) ^ 2 *
      criticalSwitch S n) atTop (𝓝 (2 * (1 - p.val) * b)) := by
  have hx := (critical_window hi hs).grows hs
  have h₀ := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hx).add he
  rw [zero_add] at h₀
  refine (h₀.const_mul (2 * (1 - p.val))).congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
  have hl := log_pos hn
  have hj : 0 < S.contaminationFisher n :=
    lt_of_lt_of_le (by linarith) (S.fisher_lower n)
  unfold fisherUnit criticalSwitch centerPrice
  field_simp
  rw [sq_sqrt hj.le]
  ring

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
