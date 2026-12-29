/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchWindow

/-! # Uniform errors throughout the price window

The two radical terms are estimated before taking their
difference. Preserving the coefficient on each locates
the price at which the logarithmic correction sets in.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}

def priceMargin (S : Schedule) (n : ℕ) (c : ℝ) :=
  √(log (S.exposure n)) - √(S.contaminationFisher n) / c

theorem InWindow.interior (h : InWindow S C) (hs : Pooled S 1) :
    ∀ᶠ n in atTop, 1 ≤ switchDistance (S.exposure n) (C n) := by
  have hc := (h.grows hs).eventually (eventually_ge_atTop 1)
  obtain ⟨_, _, b, _, hw⟩ := h
  have hr := (window_root_log.comp hs.exposure).eventually (eventually_ge_atTop (2 * b))
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1), hc, hw, hr]
    with n hn hc' hh h'
  exact window_interior hn hc' hh.2 h'

theorem InWindow.uncapped (h : InWindow S C) (hs : Pooled S 1) (hp : p.val < 1) :
    ∀ᶠ n in atTop, switchLog p (S.exposure n) (C n) ∈ Icc 0 (S.exposure n) := by
  have hh := (tendsto_sqrt_atTop.comp hs.exposure).eventually
    (eventually_ge_atTop (2 / √(1 - p.val)))
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hh,
    (h.grows hs).eventually (eventually_ge_atTop 0)] with n hn he hc
  refine ⟨switchLog_nonneg p hn.le hc, (switchLog_root hp le_rfl hn hc).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)).trans_eq (mul_self_sqrt hn.le)

theorem InWindow.margin_bound (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) :
    ∃ r : ℝ, ∀ᶠ n in atTop,
      |(√(2 * switchLog p (S.exposure n) (C n)) - √(2 * fisherKL S n (C n))) -
        priceMargin S n (C n)| ≤ r := by
  have hc := (h.grows hs).eventually (eventually_ge_atTop 1)
  obtain ⟨a, ha, b, _, hw⟩ := h
  obtain ⟨L, _, hj⟩ := contamination_info hi
  let u := (1 - p.val) * a
  let v := (1 - p.val) * (2 * b)
  have hu : 0 < u := mul_pos (sub_pos.mpr hp') ha
  have hr := ((window_root_log.comp hs.exposure).const_mul_atTop hp).eventually
    (eventually_ge_atTop v)
  refine ⟨p.val / u + 2 * √L / a ^ 2, ?_⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1), hc, hw, hr]
    with n hn hc' he h'
  have hh : √(S.contaminationFisher n) ≤ √L * √(S.exposure n) := by
    rw [← sqrt_mul' _ (S.exposure_nonneg n)]
    exact sqrt_le_sqrt (hj n)
  rw [fisher_root S n (zero_le_one.trans hc')]
  exact window_margin hn hu hp (sqrt_nonneg L) (window_unit hp' hn hc' he) h' hh ha he.1

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
