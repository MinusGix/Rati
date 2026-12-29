/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PolicyComponents
import RatiSLTExamples.PriorOddsOrder

/-! # The normalized decision problem at a finite price displacement

Keep the experiment and its price fixed when comparing
learners or evaluation priors. All predictor bounds allow
randomization conditional on the data.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

structure AtOffset (S : Schedule) (C : ℕ → ℝ) (u : ℝ) : Prop where
  bounded : BoundedInfo S
  pooled : Pooled S 1
  offset : Tendsto (fun n => informationOffset S n (C n)) atTop (𝓝 u)

theorem AtOffset.window (h : AtOffset S C u) : InWindow S C :=
  (critical_window h.bounded h.pooled).of_ratio h.pooled zero_lt_one
    (offset_relative h.bounded h.pooled h.offset)

theorem AtOffset.price (h : AtOffset S C u) :
    ∀ᶠ n in atTop, 0 ≤ C n :=
  (h.window.grows h.pooled).eventually (eventually_ge_atTop 0)

theorem AtOffset.affine (h : AtOffset S C u) (f : Predictor S) :
    ∀ᶠ n in atTop, ∀ p : unitInterval, p.val < 1 →
      scaledPolicy S C f n p = scaledPolicy S C f n 0 + atomOdds p * alarmCost S C f n := by
  filter_upwards [h.price, h.pooled.fisher.eventually (eventually_gt_atTop 0)] with n hc hn
  exact fun _ hp => scaledPolicy_affine hp hn hc f

theorem AtOffset.posterior (h : AtOffset S C u) (hp : WindowOdds S P v) :
    Tendsto (fun n => scaledPolicy S C (mixedPosterior S P C) n (P n))
      atTop (𝓝 (windowPenalty (u + v))) := by
  simp_rw [scaledPolicy_posterior]
  exact hp.constant h.bounded h.pooled h.offset

theorem AtOffset.posterior_slab (h : AtOffset S C u) :
    Tendsto (fun n => scaledPolicy S C (mixedPosterior S (fun _ => 0) C) n 0)
      atTop (𝓝 1) := by
  refine (h.window.exact_slab h.bounded h.pooled).congr ?_
  exact fun n => (scaledPolicy_posterior S C (fun _ => 0) n).symm

theorem AtOffset.optimal (h : AtOffset S C u) (hp : WindowOdds S P v) (f : Predictor S) :
    ∀ᶠ n in atTop,
      scaledPolicy S C (mixedPosterior S P C) n (P n) ≤ scaledPolicy S C f n (P n) := by
  filter_upwards [h.price, h.pooled.exposure.eventually (eventually_gt_atTop 0), hp.interior]
    with n hc hn hq
  rw [scaledPolicy_posterior]
  exact scaledPolicy_lower hq.2 hn hc f

theorem AtOffset.floor (h : AtOffset S C u) (hp : WindowOdds S P v)
    (f : Predictor S) (hr : r < windowPenalty (u + v)) :
    ∀ᶠ n in atTop, r < scaledPolicy S C f n 0 + atomOdds (P n) * alarmCost S C f n := by
  filter_upwards [h.affine f, hp.interior, h.optimal hp f,
    (h.posterior hp).eventually_const_lt hr] with n ha hn ho he
  rw [← ha (P n) hn.2]
  exact he.trans_le ho

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
