/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FisherProfile
import RatiSLT.RootWindow
import RatiSLT.WindowFactors
import RatiSLTExamples.ExposureSwitch

/-! # Scales for the prior and the oracle throughout the price window

Both the design factor in the odds and the oracle cutoff in
Fisher units have order square root log exposure.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {C : ℕ → ℝ} {P : ℕ → unitInterval}
    {c a b L r u : ℝ}

theorem InWindow.factors (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
      designFactor (S.exposure n) (S.contaminationFisher n) (C n) ∈
        Icc (a * √(log (S.exposure n))) (b * √(log (S.exposure n))) ∧
      fisherScale S n * switchPoint (C n) ∈
        Icc (a * √(log (S.exposure n))) (b * √(log (S.exposure n))) := by
  obtain ⟨L, hl, hj⟩ := contamination_info hi
  have hc := (h.grows hs).eventually (eventually_ge_atTop 1)
  obtain ⟨a, ha, b, hb, hw⟩ := h
  refine ⟨1 / b, by positivity, max (L / a) (√L / a), by positivity, ?_⟩
  filter_upwards [hw, hc, hs.exposure.eventually (eventually_gt_atTop 1)] with n hn hc' ht
  obtain ⟨h₁, h₂⟩ := window_factors ht ha hb hc' hn (S.fisher_lower n) (hj n)
  rw [fisherScale, switchPoint, ← div_eq_mul_inv]
  exact ⟨⟨le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right one_le_two hb.le) (sqrt_nonneg _)) h₁.1,
    h₁.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))⟩,
    h₂.1, h₂.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))⟩

theorem InWindow.oracle_error (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1) :
    Tendsto (fun n => √(S.contaminationFisher n) / C n - fisherScale S n * switchPoint (C n))
      atTop (𝓝 0) := by
  obtain ⟨L, _, hj⟩ := contamination_info hi
  obtain ⟨a, ha, _, _, hw⟩ := h
  have hh := (widthPrice_grows.comp hs.exposure).inv_tendsto_atTop.const_mul (√L / a ^ 2)
  rw [mul_zero] at hh
  have he := hw.and (hs.exposure.eventually (eventually_gt_atTop 1))
  unfold fisherScale switchPoint
  simp only [← div_eq_mul_inv]
  exact squeeze_zero' (he.mono fun n hn => (price_shift_error hn.2 ha hn.1.1 (hj n)).1)
    (he.mono fun n hn => (price_shift_error hn.2 ha hn.1.1 (hj n)).2) hh

theorem InWindow.range (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : ∀ᶠ n in atTop, (P n).val < 1)
    (hu : ∀ᶠ n in atTop, √(2 * switchLog (P n) (S.contaminationFisher n) (C n)) ≤
      L * √(log (S.exposure n))) : FisherRange S P C := by
  obtain ⟨a, ha, b, _, hw⟩ := h.factors hi hs
  have hr : CubicRange (fisherScale S) (fun n => √(log (S.exposure n))) :=
    log_cubic_range hs.exposure (fun n => (show S.exposure n ≤ 4 * S.exposure n by
      linarith only [S.exposure_nonneg n]).trans (S.fisher_lower n))
  refine ⟨hp, (h.grows hs).eventually (eventually_ge_atTop 0), hr.compare (K := max b L) ?_ ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (hr.grow.const_mul_atTop ha)
    exact hw.mono fun _ hn => hn.2.1.trans (le_max_left _ _)
  filter_upwards [hw, hu] with n hn he
  rw [fisherCenter, scoreCenter, max_mul_of_nonneg _ _ (sqrt_nonneg _)]
  exact max_le_max hn.2.2 he

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
