/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriceTolerance

/-! # The price tolerance at and below the second-moment boundary

When the second moment is learned at a polynomial rate, a price
imbalance of the same order as the current mismatch preserves the
equal-price regret rate, regardless of the headcount exponent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
open Asymptotics Rati.Math
variable {β : ℝ}
open Real

theorem paired_tolerance (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i) :
    tolerance S =Θ[atTop] fun n =>
      precisionRate (1 + β - 2 * α) n / precisionRate (1 + β - 4 * α) n :=
  (power_mean_rate h (fun i => le_trans (by decide) (hm i))).div (power_second_rate h hm)

/-- In the interior the number of people drops out. -/
theorem paired_tolerance_interior (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (ha : 4 * α < 1 + β) :
    tolerance S =Θ[atTop] fun n => (n : ℝ) ^ (-α) := by
  apply (paired_tolerance h hm).trans_eventuallyEq
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht : 0 < 1 + β - 2 * α := by linarith only [ha, h.decay_pos]
  rw [precisionRate_growing ht, precisionRate_growing (sub_pos.mpr ha),
    ← Real.rpow_sub (by positivity : (0 : ℝ) < n)]
  congr 1
  ring

theorem paired_tolerance_boundary (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (ha : 4 * α = 1 + β) :
    tolerance S =Θ[atTop] fun n => (n : ℝ) ^ (-α) * √(Real.log n) := by
  apply (paired_tolerance h hm).trans_eventuallyEq
  have ht : 0 < 1 + β - 2 * α := by linarith only [ha, h.decay_pos]
  refine .of_forall fun n => ?_
  dsimp only
  rw [precisionRate_growing ht, show (1 + β - 2 * α) / 2 = α by linarith,
    ← ha, sub_self, precisionRate_critical, div_inv_eq_mul]

theorem paired_tolerance_finite (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (ha : 1 + β < 4 * α) :
    tolerance S =Θ[atTop] precisionRate (1 + β - 2 * α) := by
  apply (paired_tolerance h hm).trans_eventuallyEq
  exact .of_forall fun n => by simp only [precisionRate_finite (sub_neg.mpr ha), div_one]

theorem single_tolerance (h : PowerPanels S α β) (hm : ∀ i, S.m i = 1) :
    tolerance S =Θ[atTop] precisionRate (1 + β - 2 * α) := by
  have ht : tolerance S = fun n => S.modulus n (moment 1) := by
    funext n
    rw [tolerance, single_second hm, div_one]
  rw [ht]
  exact power_mean_rate h (fun i => (hm i).ge)

theorem paired_equal_rate_iff (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (ha : 4 * α < 1 + β) (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    ((fun n => risk S n (C n)) =Θ[atTop] fun n => risk S n 1) ↔
      (fun n => |C n - 1|) =O[atTop] (fun n => (n : ℝ) ^ (-α)) :=
  (tolerance_iff S hc).trans (paired_tolerance_interior h hm ha).isBigO_congr_right

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
