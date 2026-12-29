/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FisherDisplacement
import RatiSLTExamples.WindowEstimate

/-! # An additive approximation with explicit leading coefficient

Measuring loss in Fisher units identifies the coefficient of
the squared positive margin. The error in root loss stays
bounded, even across the change of scale at the transition.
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

def fisherUnit (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  2 * ((1 - p.val) * (1 + c)) / S.contaminationFisher n

theorem fisherUnit_pos (hp : p.val < 1) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    0 < fisherUnit S p n c :=
  div_pos (mul_pos zero_lt_two (mul_pos (sub_pos.mpr hp) (by positivity)))
    (lt_of_lt_of_le (by positivity) (S.fisher_lower n))

theorem fisher_root_risk (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (P n).val < 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) {K : ℝ}
    (hu : ∀ᶠ n in atTop, switchLog (P n) (S.exposure n) (C n) ≤ K * √(S.exposure n)) :
    ∃ a > (0 : ℝ), ∀ᶠ n in atTop,
    |√(switchRisk S (P n) n (C n) / fisherUnit S (P n) n (C n)) -
      max (fisherMargin S (P n) n (C n)) 0| ≤ a := by
  have hc' := hc.mono fun _ h => zero_le_two.trans h
  obtain ⟨d, hd, h⟩ := effective_displacement hi hs P hc' hu
  obtain ⟨a, ha, hh⟩ := posterior_switch_bounds hi
  obtain ⟨L, hl, h₁⟩ := contamination_info hi
  refine ⟨√L * a + d, by positivity, ?_⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc, hp,
    radius_exact hi hs P hc' hu, h] with n hn hc₀ hp₀ he hd'
  have hj : 0 < S.contaminationFisher n := lt_of_lt_of_le (by positivity) (S.fisher_lower n)
  have hr := (hh n hn _ hp₀ _ hc₀ he).2
  unfold switchUnit excessWidth at hr
  exact (abs_sub_le _ _ _).trans (add_le_add (fisher_rescale hn hj (h₁ n) ha.le hr) hd')

theorem InWindow.root_risk (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) :
    ∃ a : ℝ, ∀ᶠ n in atTop,
    |√(switchRisk S p n (C n) / fisherUnit S p n (C n)) -
      max (priceMargin S n (C n)) 0| ≤ a := by
  have hc := (h.grows hs).eventually (eventually_ge_atTop 2)
  have hn := hs.exposure.eventually (eventually_gt_atTop 0)
  obtain ⟨a, _, h₁⟩ := fisher_root_risk hi hs (fun _ => p) (.of_forall fun _ => hp') hc
    (K := 2 / √(1 - p.val)) ((hn.and hc).mono fun _ h' =>
      switchLog_root hp' le_rfl h'.1 (zero_le_two.trans h'.2))
  obtain ⟨b, h₂⟩ := h.margin_bound hi hs hp hp'
  refine ⟨a + b, ?_⟩
  filter_upwards [h₁, h₂] with n he he'
  exact (abs_sub_le _ _ _).trans (add_le_add he ((abs_max_sub_max_le_abs _ _ _).trans he'))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
