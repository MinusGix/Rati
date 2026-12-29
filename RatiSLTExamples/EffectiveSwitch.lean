/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PosteriorSwitch
import RatiSLTExamples.FisherPrices

/-! # Prediction at an effective decision threshold

This estimate tracks the posterior action and the leading
constant of its loss. It applies whenever the prior budget
is attained before the cap on the information radius.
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

theorem posterior_switch_bounds (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval), p.val < 1 →
      ∀ c, 2 ≤ c → Switch.divergence (contaminationLaw S n) (priceRadius S p n c) =
        switchLog p (S.exposure n) c →
      √(S.exposure n) * disagreement (contaminationLaw S n) (posteriorSwitch S p n c)
        (effectiveSwitch S p n c) ≤ K ∧
      |√(switchRisk S p n c / (2 * switchUnit p (S.exposure n) c)) -
        excessWidth S p n c| ≤ K := by
  obtain ⟨k, hk, L, hl, h⟩ := contamination_geometry hi
  refine ⟨actionConstant k L, actionConstant_pos _ _, fun n hn p hp c hc he => ?_⟩
  have hc' := zero_le_two.trans hc
  have hf := posterior_optimal hp hn hc'
  have hx := priceRadius_spec hi p n hc'
  have hw : 0 < switchPoint c := by unfold switchPoint; positivity
  have hw' := (switch_third hc).trans (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2)
  have hu := switchLog_nonneg p hn.le hc'
  rw [posterior_normalized hp hn hc']
  exact ⟨(h n).optimal_disagreement hf hn hk hl hu hx he hw hw',
    (h n).optimal_root hf hn hk hl hu hx he hw hw'⟩

theorem radius_exact (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 0 ≤ C n) {K : ℝ}
    (hu : ∀ᶠ n in atTop, switchLog (P n) (S.exposure n) (C n) ≤ K * √(S.exposure n)) :
    ∀ᶠ n in atTop, Switch.divergence (contaminationLaw S n) (priceRadius S (P n) n (C n)) =
      switchLog (P n) (S.exposure n) (C n) := by
  obtain ⟨k, hk, _, _, h⟩ := contamination_geometry hi
  have hd := (tendsto_sqrt_atTop.comp hs.exposure).eventually (eventually_ge_atTop (4 * K / k))
  filter_upwards [hd, hc, hu] with n hd' hc' hu'
  have hx := priceRadius_spec hi (P n) n hc'
  rcases hx.exact_or_cap with he|he
  · exact he
  have hh := ((h n).bounds hx.half).1
  rw [he] at hh
  have ha := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp hd') (sqrt_nonneg (S.exposure n))
  change √_ * _ ≤ √(S.exposure n) * (√(S.exposure n) * k) at ha
  rw [← mul_assoc _ _ k, mul_self_sqrt (S.exposure_nonneg n)] at ha
  exact le_antisymm hx.cost (hu'.trans (by linarith only [ha, hh]))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
