/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FisherRootRisk
import RatiSLT.RootLossLimit
import RatiSLTExamples.ExposureSwitch

/-! # Sharp asymptotics away from the bounded margin regime

These equivalents allow a moving prior, changing prices,
and nonconvergent record efficiencies. The limit formula
inside the transition window also covers its lower side.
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

theorem fisher_equivalent (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (P n).val < 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) {K : ℝ}
    (hu : ∀ᶠ n in atTop, switchLog (P n) (S.exposure n) (C n) ≤ K * √(S.exposure n))
    (hm : Tendsto (fun n => fisherMargin S (P n) n (C n)) atTop atTop) :
    (fun n => switchRisk S (P n) n (C n)) ~[atTop] fun n =>
      fisherUnit S (P n) n (C n) * fisherMargin S (P n) n (C n) ^ 2 := by
  obtain ⟨_, _, hh⟩ := fisher_root_risk hi hs P hp hc hu
  refine root_loss_equivalent hm (.of_forall fun n =>
    (S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _) ?_ hh
  filter_upwards [hp, hs.exposure.eventually (eventually_gt_atTop 0), hc] with n h hn h'
  exact fisherUnit_pos h hn (zero_le_two.trans h')

theorem InWindow.margin_equivalent (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1)
    (hm : Tendsto (fun n => priceMargin S n (C n)) atTop atTop) :
    bestRisk S (equalMeanPrior p uniformWeight 0) C ~[atTop] fun n =>
      fisherUnit S p n (C n) * priceMargin S n (C n) ^ 2 := by
  obtain ⟨_, hh⟩ := h.root_risk hi hs hp hp'
  refine root_loss_equivalent hm (.of_forall fun n =>
    (S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _) ?_ hh
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0),
    (h.grows hs).eventually (eventually_ge_atTop 0)] with n hn hc
  exact fisherUnit_pos hp' hn hc

theorem InWindow.margin_limit (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (ht : Tendsto X atTop atTop)
    (hm : Tendsto (fun n => priceMargin S n (C n) / X n) atTop (𝓝 r)) :
    Tendsto (fun n => switchRisk S p n (C n) / (fisherUnit S p n (C n) * X n ^ 2))
      atTop (𝓝 (max r 0 ^ 2)) := by
  obtain ⟨_, hh⟩ := h.root_risk hi hs hp hp'
  refine root_loss_limit ht hm (.of_forall fun n =>
    (S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _) ?_ hh
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0),
    (h.grows hs).eventually (eventually_ge_atTop 0)] with n hn hc
  exact fisherUnit_pos hp' hn hc

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
