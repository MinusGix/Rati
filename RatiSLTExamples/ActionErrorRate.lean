/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UniformPrediction

/-! # Rates for action disagreement and minimax regret

With an attained radius, the posterior has the right order
of uniform loss against the effective threshold. With zero
atom, this is exactly the actual prediction threshold.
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

theorem actionError_rate (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hp : ∀ᶠ n in atTop, (P n).val < 1) (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (he : ∀ᶠ n in atTop, Switch.divergence (contaminationLaw S n) (priceRadius S (P n) n (C n)) =
      switchLog (P n) (S.exposure n) (C n)) :
    (fun n => actionError S (P n) n (C n)) =Θ[atTop] fun n =>
      min (effectiveSwitch S (P n) n (C n)) (1 / √(S.exposure n)) := by
  obtain ⟨a, ha, hl⟩ := segment_max_lower hi
  obtain ⟨b, _, hu⟩ := actionError_upper hi
  have hn := hs.exposure.eventually (eventually_gt_atTop 0)
  refine Spike.order_of_bounds (b := b) ha ?_ ?_
  · filter_upwards [hc, hn] with n h h'
    have := zero_le_two.trans h
    unfold effectiveSwitch switchPoint
    positivity
  filter_upwards [hp, hc, hn, he] with n h h' h₁ h₂
  exact ⟨(hl n h₁ _ (effectiveSwitch_mem hi (P n) n h') _).trans
    (posterior_at_effective hi h h₁ h'), hu n h₁ _ h _ h' h₂⟩

theorem segment_posterior_rate (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    (fun n => posteriorMaximum S 0 n (C n)) =Θ[atTop] fun n =>
      segmentRate (S.exposure n) (C n) := by
  obtain ⟨a, ha, hl⟩ := segment_lower hi
  obtain ⟨b, _, hu⟩ := segment_upper hi
  have hn := hs.exposure.eventually (eventually_gt_atTop 0)
  refine Spike.order_of_bounds (b := b) ha ?_ ?_
  · filter_upwards [hc, hn] with n h h'
    have := zero_le_two.trans h
    unfold segmentRate
    positivity
  filter_upwards [hc, hn] with n h h'
  exact ⟨hl n h' _ h _, hu n h' _ h⟩

theorem segment_competitive (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ c, 2 ≤ c → ∀ f,
      posteriorMaximum S 0 n c ≤ K * segmentMaximum S n c f := by
  obtain ⟨a, ha, hl⟩ := segment_lower hi
  obtain ⟨b, hb, hu⟩ := segment_upper hi
  refine ⟨b / a, by positivity, fun n hn c hc f => (hu n hn _ hc).trans ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left (hl n hn c hc f) hb.le]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
