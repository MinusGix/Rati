/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.WindowEstimate

/-! # The regret profile throughout the critical price window

A fixed atom costs an extra factor of order one plus the
squared positive part of the signed margin. The formula
applies even if the price crosses the threshold infinitely often.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}

def marginCost (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  min (switchDistance (S.exposure n) c) 1 +
    Switch.gap (S.exposure n) (switchLog p (S.exposure n) c) (fisherKL S n c)

theorem InWindow.margin_order (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) :
    (fun n => marginCost S p n (C n)) =Θ[atTop]
      fun n => windowPenalty (priceMargin S n (C n)) := by
  obtain ⟨r, hr⟩ := h.margin_bound hi hs hp hp'
  refine Spike.order_of_bounds (b := 2 + 2 * r ^ 2)
    (by positivity : 0 < (2 * (2 + 2 * r ^ 2))⁻¹)
    (.of_forall fun n => windowPenalty_pos _) ?_
  filter_upwards [hr, h.interior hs, h.uncapped hs hp'] with n he hn hu
  rw [marginCost, min_eq_right hn, inv_mul_le_iff₀ (by positivity)]
  exact gap_margin hu he

theorem InWindow.regret (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) :
    bestRisk S (equalMeanPrior p uniformWeight 0) C =Θ[atTop] fun n =>
      windowRate (S.exposure n) * windowPenalty (priceMargin S n (C n)) := by
  have hn := hs.exposure.eventually (eventually_gt_atTop 0)
  have hc := (h.grows hs).eventually (eventually_ge_atTop 2)
  exact (fisher_prices hi (fun _ => p) hn hc hp' (.of_forall fun _ => le_rfl)).trans
    ((h.unit_rate hs hp').mul (h.margin_order hi hs hp hp'))

theorem InWindow.slab (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1) :
    bestRisk S (equalMeanPrior 0 uniformWeight 0) C =Θ[atTop]
      fun n => windowRate (S.exposure n) := by
  have hn := hs.exposure.eventually (eventually_gt_atTop 0)
  have hc := (h.grows hs).eventually (eventually_ge_atTop 2)
  have hp : (0 : unitInterval).val < 1 := zero_lt_one
  refine (fisher_prices hi (fun _ => 0) hn hc hp (.of_forall fun _ => le_rfl)).trans
    (EventuallyEq.trans_isTheta ?_ (h.unit_rate hs hp))
  filter_upwards [h.interior hs] with n he
  have hb := S.exposure_nonneg n
  simp [fisherFormula, Switch.gap, switchLog, min_eq_right he, min_eq_right hb]

theorem InWindow.relative_to_slab (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) :
    (fun n => switchRisk S p n (C n) / switchRisk S 0 n (C n)) =Θ[atTop]
      fun n => windowPenalty (priceMargin S n (C n)) := by
  refine ((h.regret hi hs hp hp').div (h.slab hi hs)).trans_eventuallyEq ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
  exact mul_div_cancel_left₀ _ (windowRate_pos hn).ne'

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
