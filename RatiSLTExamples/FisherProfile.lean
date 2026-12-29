/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FisherNormalization

/-! # Exact posterior regret and action frequency with a moving prior

The atom can shrink to zero, and the price can move. The
center must diverge while its cube is little-o of the square
root of Fisher information.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {C : ℕ → ℝ} {P : ℕ → unitInterval} {p : unitInterval} {c : ℝ}

structure FisherRange (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ) : Prop where
  prior : ∀ᶠ n in atTop, (P n).val < 1
  price : ∀ᶠ n in atTop, 0 ≤ C n
  range : CubicRange (fisherScale S) (fun n => fisherCenter S (P n) n (C n))

theorem FisherRange.info (h : FisherRange S P C) :
    ∀ᶠ n in atTop, 0 < S.contaminationFisher n := by
  filter_upwards [h.range.info.eventually (eventually_gt_atTop 0)] with n hn
  exact sqrt_pos.mp hn

theorem FisherRange.profile_at (h : FisherRange S P C) :
    ∀ᶠ n in atTop, ProfileAt (contaminationLaw S n) (posteriorSwitch S (P n) n (C n))
      (fisherScale S n) (switchPoint (C n)) (switchLog (P n) (S.contaminationFisher n) (C n))
      (fisherCenter S (P n) n (C n)) := by
  filter_upwards [h.info, h.prior, h.price] with n hn hp hc using posterior_profile hp hn hc

theorem FisherRange.action (h : FisherRange S P C) (hi : BoundedInfo S) :
    Tendsto (fun n => fisherScale S n * posteriorFrequency S (P n) n (C n) -
      fisherCenter S (P n) n (C n)) atTop (𝓝 0) := by
  obtain ⟨K, hk⟩ := scored_signs hi
  exact hk.frequency_limit h.range h.profile_at

theorem FisherRange.regret (h : FisherRange S P C) (hi : BoundedInfo S) :
    Tendsto (fun n => (switchRisk S (P n) n (C n) / fisherUnit S (P n) n (C n) -
      (1 + fisherGap S (P n) n (C n) ^ 2)) / (1 + fisherGap S (P n) n (C n))) atTop (𝓝 0) := by
  obtain ⟨K, hk⟩ := scored_signs hi
  refine (hk.profile h.range h.profile_at).congr' ?_
  filter_upwards [h.info, h.prior, h.price] with n hn hp hc
  rw [fisher_normalized hp hn hc]
  rfl

theorem FisherRange.ratio (h : FisherRange S P C) (hi : BoundedInfo S) :
    Tendsto (fun n => switchRisk S (P n) n (C n) / fisherUnit S (P n) n (C n) /
      (1 + fisherGap S (P n) n (C n) ^ 2)) atTop (𝓝 1) := by
  obtain ⟨K, hk⟩ := scored_signs hi
  refine (hk.ratio h.range h.profile_at).congr' ?_
  filter_upwards [h.info, h.prior, h.price] with n hn hp hc
  rw [fisher_normalized hp hn hc]
  rfl

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
