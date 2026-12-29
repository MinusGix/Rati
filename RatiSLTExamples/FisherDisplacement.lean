/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EffectiveSwitch
import RatiSLT.FisherRadius
import RatiSLTExamples.SwitchWindow

/-! # Locating the effective switch from the design

The Fisher approximation works at the inverse divergence
itself. The positive part selects the side of the transition
where protecting the endpoint displaces the ordinary switch.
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

def fisherMargin (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  √(2 * switchLog p (S.exposure n) c) - √(2 * fisherKL S n c)

theorem fisherMargin_eq (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c) :
    fisherMargin S p n c =
    √(2 * switchLog p (S.exposure n) c) - √(S.contaminationFisher n) * switchPoint c := by
  rw [fisherMargin, fisher_root _ _ hc, div_eq_mul_inv, switchPoint]

theorem radius_fisher_bound (hi : BoundedInfo S) (K : ℝ) :
    ∃ a > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ), 0 ≤ c →
    Switch.divergence (contaminationLaw S n) (priceRadius S p n c) =
      switchLog p (S.exposure n) c → switchLog p (S.exposure n) c ≤ K * √(S.exposure n) →
      |√(S.contaminationFisher n) * (priceRadius S p n c).val -
        √(2 * switchLog p (S.exposure n) c)| ≤ a := by
  obtain ⟨k, hk, _, _, h⟩ := contamination_geometry hi
  obtain ⟨A, ha, h₁⟩ := contamination_cubic hi
  refine ⟨√(2 * A ^ 2 * (1 + (K / k) ^ 2)), by positivity, fun n hn p c hc he hu => ?_⟩
  have hx := priceRadius_spec hi p n hc
  have hh := h₁ n (priceRadius S p n c) hx.half
  rw [he] at hh
  exact fisher_radius hn hk (S.fisher_lower n) (priceRadius S p n c).property.1
    (((h n).bounds hx.half).1.trans hx.cost) hh hu

theorem effective_displacement (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 0 ≤ C n) {K : ℝ}
    (hu : ∀ᶠ n in atTop, switchLog (P n) (S.exposure n) (C n) ≤ K * √(S.exposure n)) :
    ∃ a > (0 : ℝ), ∀ᶠ n in atTop,
    |√(S.contaminationFisher n) * (effectiveSwitch S (P n) n (C n) - switchPoint (C n)) -
      max (fisherMargin S (P n) n (C n)) 0| ≤ a := by
  obtain ⟨a, ha, hh⟩ := radius_fisher_bound hi K
  refine ⟨a, ha, ?_⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc,
    radius_exact hi hs P hc hu, hu] with n hn hc' he hu'
  rw [fisherMargin_eq _ _ _ hc']
  exact (fisher_displacement _ _ _ _).trans (hh n hn (P n) (C n) hc' he hu')

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
