/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.InformationOffset

/-! # The limiting constant at finite price displacement

If price moves by u information widths and log prior odds
by v times square root log exposure, the normalized regret
tends to one plus the squared positive part of u + v.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {C : ℕ → ℝ} {P : ℕ → unitInterval} {p : unitInterval}
    {c a b r u v : ℝ}

theorem WindowOdds.constant (h : WindowOdds S P v) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hu : Tendsto (fun n => informationOffset S n (C n)) atTop (𝓝 u)) :
    Tendsto (fun n => switchRisk S (P n) n (C n) / fisherUnit S (P n) n (C n))
      atTop (𝓝 (windowPenalty (u + v))) := by
  have hw := (critical_window hi hs).of_ratio hs zero_lt_one (offset_relative hi hs hu)
  have hc : Continuous windowPenalty := by unfold windowPenalty; fun_prop
  have ht := (h.profile hw hi hs).mul (hc.tendsto (u + v) |>.comp
    ((offset_margin hi hs hu).add_const v))
  rw [one_mul] at ht
  exact ht.congr fun _ => div_mul_cancel₀ _ (windowPenalty_pos _).ne'

theorem WindowOdds.displacement (h : WindowOdds S P v) (hi : BoundedInfo S)
    (hs : Pooled S 1) (hu : Tendsto (fun n => informationOffset S n (C n)) atTop (𝓝 u)) :
    Tendsto (fun n => fisherScale S n * (posteriorFrequency S (P n) n (C n) -
      switchPoint (C n))) atTop (𝓝 (max (u + v) 0)) := by
  have hw := (critical_window hi hs).of_ratio hs zero_lt_one (offset_relative hi hs hu)
  have ht := (h.action hw hi hs).add (((offset_margin hi hs hu).add_const v).max
    (tendsto_const_nhds (x := (0 : ℝ))))
  simpa only [zero_add, sub_add_cancel] using ht

theorem WindowOdds.regret_limit (h : WindowOdds S P v) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hu : Tendsto (fun n => informationOffset S n (C n)) atTop (𝓝 u)) :
    Tendsto (fun n => √(S.contaminationFisher n) * √(log (S.exposure n)) *
      switchRisk S (P n) n (C n) / (2 * (1 - (P n).val))) atTop
        (𝓝 (windowPenalty (u + v))) := by
  have hr := offset_relative hi hs hu
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((critical_window hi hs).grows hs)).add hr
  rw [zero_add] at ht
  have he := (h.constant hi hs hu).mul ht
  rw [mul_one] at he
  refine he.congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1), h.interior,
    ((critical_window hi hs).of_ratio hs zero_lt_one hr).grows hs |>.eventually
      (eventually_gt_atTop 0)] with n hn hp hc
  have hl := log_pos hn
  have hj := (show 0 < 4 * S.exposure n by linarith).trans_le (S.fisher_lower n)
  have hv := sub_pos.mpr hp.2
  rw [← add_div, fisherUnit, criticalSwitch, centerPrice]
  field_simp
  rw [sq_sqrt hj.le]

theorem transition_constant (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hj : Tendsto (fun n => S.contaminationFisher n / S.exposure n) atTop (𝓝 r))
    (hu : Tendsto (fun n => priceOffset S n (C n)) atTop (𝓝 u)) :
    Tendsto (fun n => √(S.contaminationFisher n) * √(log (S.exposure n)) *
      switchRisk S p n (C n) / (2 * (1 - p.val))) atTop (𝓝 (windowPenalty (u / √r))) := by
  simpa only [add_zero] using
    (WindowOdds.fixed hs hp).regret_limit hi hs (offset_price hs hr hj hu)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
