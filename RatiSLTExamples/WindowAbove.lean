/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.WindowWidth

/-! # Paying a fixed fraction above the threshold

A nonzero excess in price as a fraction of price itself
costs a whole logarithm relative to the interior rate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}

theorem priceMargin_log (hb : 1 < S.exposure n) (hl : 1 ≤ log (S.exposure n))
    (hc : 0 < c) (ha : a < 1) (he : criticalSwitch S n ≤ a * c) :
    windowPenalty (priceMargin S n c) ∈
      Icc ((1 - a) ^ 2 * log (S.exposure n)) (2 * log (S.exposure n)) := by
  let r := √(log (S.exposure n))
  have hr : 0 ≤ r := sqrt_nonneg _
  have hr' : r ^ 2 = log (S.exposure n) := sq_sqrt (log_pos hb).le
  have hn : √(S.contaminationFisher n) / c ≤ a * r := by
    rw [div_le_iff₀ hc]
    refine le_trans (le_of_eq (centerPrice_mul hb _).symm) ?_
    exact (mul_le_mul_of_nonneg_right he hr).trans_eq (by ring)
  have hx : (1 - a) * r ≤ priceMargin S n c := by
    unfold priceMargin
    change _ ≤ r - _
    linarith only [hn]
  have hy : priceMargin S n c ≤ r := sub_le_self _ (div_nonneg (sqrt_nonneg _) hc.le)
  have hz := mul_nonneg (sub_pos.mpr ha).le hr
  rw [windowPenalty, max_eq_left (hz.trans hx)]
  have hlo := pow_le_pow_left₀ hz hx 2
  have hhi := pow_le_pow_left₀ (hz.trans hx) hy 2
  rw [mul_pow, hr'] at hlo
  rw [hr'] at hhi
  exact ⟨hlo.trans (le_add_of_nonneg_left zero_le_one), by linarith⟩

theorem InWindow.above (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (ha : a < 1)
    (he : ∀ᶠ n in atTop, criticalSwitch S n ≤ a * C n) :
    bestRisk S (equalMeanPrior p uniformWeight 0) C =Θ[atTop]
      fun n => √(log (S.exposure n)) / √(S.exposure n) := by
  have hb := hs.exposure.eventually (eventually_gt_atTop 1)
  have hc := (h.grows hs).eventually (eventually_gt_atTop 0)
  have hl := (tendsto_log_atTop.comp hs.exposure).eventually (eventually_ge_atTop 1)
  have hh : (fun n => windowPenalty (priceMargin S n (C n))) =Θ[atTop]
      fun n => log (S.exposure n) := by
    refine Spike.order_of_bounds (b := 2) (pow_pos (sub_pos.mpr ha) 2)
      (hb.mono fun _ h => log_pos h) ?_
    filter_upwards [hb, hl, hc, he] with n hn hn' h' h'' using priceMargin_log hn hn' h' ha h''
  refine (h.regret hi hs hp hp').trans
    (((isTheta_refl _ _).mul hh).trans_eventuallyEq ?_)
  filter_upwards [hb] with n hn using windowRate_mul hn

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
