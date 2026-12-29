/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.WindowProfile
import RatiSLTExamples.RelativePrice

/-! # A price width in Fisher units

Using square root information divided by log exposure as
the width gives a common displacement coordinate even if
the information to exposure ratio oscillates.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {C : ℕ → ℝ} {c r u : ℝ}

def informationWidth (S : Schedule) (n : ℕ) :=
  √(S.contaminationFisher n) / log (S.exposure n)

def informationOffset (S : Schedule) (n : ℕ) (c : ℝ) :=
  (c - criticalSwitch S n) / informationWidth S n

theorem informationWidth_pos (hn : 1 < S.exposure n) : 0 < informationWidth S n :=
  div_pos (sqrt_pos.mpr ((show 0 < 4 * S.exposure n by linarith).trans_le (S.fisher_lower n)))
    (log_pos hn)

theorem informationWidth_eq (hn : 1 < S.exposure n) :
    informationWidth S n = criticalSwitch S n / √(log (S.exposure n)) := by
  rw [criticalSwitch, centerPrice, div_div, mul_self_sqrt (log_pos hn).le, informationWidth]

theorem informationOffset_eq (hn : 1 < S.exposure n) (c : ℝ) :
    informationOffset S n c = priceOffset S n c / √(S.contaminationFisher n / S.exposure n) := by
  have hb := zero_lt_one.trans hn
  rw [informationOffset, priceOffset, div_div, sqrt_div (S.fisher_nonneg n),
    widthPrice, informationWidth]
  congr 1
  field_simp

theorem offset_price (hs : Pooled S 1) (hr : 0 < r)
    (hj : Tendsto (fun n => S.contaminationFisher n / S.exposure n) atTop (𝓝 r))
    (hu : Tendsto (fun n => priceOffset S n (C n)) atTop (𝓝 u)) :
    Tendsto (fun n => informationOffset S n (C n)) atTop (𝓝 (u / √r)) := by
  refine (hu.div hj.sqrt (sqrt_pos.mpr hr).ne').congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
  exact (informationOffset_eq hn _).symm

theorem offset_relative (hi : BoundedInfo S) (hs : Pooled S 1)
    (hu : Tendsto (fun n => informationOffset S n (C n)) atTop (𝓝 u)) :
    Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 1) := by
  have hh := (hu.div_atTop (window_root_log.comp hs.exposure)).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1),
    ((critical_window hi hs).grows hs).eventually (eventually_gt_atTop 0)] with n hn hc
  have := log_pos hn
  rw [Function.comp_apply, informationOffset, informationWidth_eq hn]
  field_simp
  ring

theorem offset_margin (hi : BoundedInfo S) (hs : Pooled S 1)
    (hu : Tendsto (fun n => informationOffset S n (C n)) atTop (𝓝 u)) :
    Tendsto (fun n => priceMargin S n (C n)) atTop (𝓝 u) := by
  have he := offset_relative hi hs hu
  have hh := hu.div he one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1),
    ((critical_window hi hs).of_ratio hs zero_lt_one he).grows hs |>.eventually
      (eventually_gt_atTop 0)] with n hn hc
  have hl := log_pos hn
  have hj := (show 0 < 4 * S.exposure n by linarith).trans_le (S.fisher_lower n)
  rw [Pi.div_apply, informationOffset, informationWidth_eq hn, criticalSwitch, centerPrice,
    priceMargin]
  field_simp

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
