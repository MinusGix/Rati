/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerTolerance

/-! # Prices tending to equality that still reward pairing

Match the price imbalance to the tolerance. Paired records keep
the equal-price regret rate while the ratio of paired to single
regret is of the same order as the error in the second moment.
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
variable {T : Schedule}

/-- Choose the relative scale of the mean and spread errors.
This depends only on the two exponents and the horizon. -/
def matchedPrice (α β : ℝ) (n : ℕ) :=
  1 + precisionRate (1 + β - 2 * α) n / precisionRate (1 + β - 4 * α) n

theorem matchedPrice_gap (α β : ℝ) (n : ℕ) :
    |matchedPrice α β n - 1| =
      precisionRate (1 + β - 2 * α) n / precisionRate (1 + β - 4 * α) n := by
  rw [matchedPrice, add_sub_cancel_left, abs_of_nonneg]
  exact div_nonneg (precisionRate_nonneg _ _) (precisionRate_nonneg _ _)

theorem tolerance_vanishes (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (ha : 4 * α ≤ 1 + β) : Tendsto (tolerance S) atTop (𝓝 0) := by
  rcases ha.eq_or_lt with he | he
  · apply (paired_tolerance_boundary h hm he).tendsto_zero_iff.mpr
    have ht := (isLittleO_log_rpow_rpow_atTop (1 / 2 : ℝ) h.decay_pos).tendsto_div_nhds_zero
    apply (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr
    intro n
    simp only [Function.comp_apply, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _),
      div_eq_mul_inv, mul_comm]
  exact (paired_tolerance_interior h hm he).tendsto_zero_iff.mpr
    ((tendsto_rpow_neg_atTop h.decay_pos).comp tendsto_natCast_atTop_atTop)

theorem matchedPrice_limit (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (ha : 4 * α ≤ 1 + β) : Tendsto (matchedPrice α β) atTop (𝓝 1) := by
  have ht := (paired_tolerance h hm).tendsto_zero_iff.mp (tolerance_vanishes h hm ha)
  unfold matchedPrice
  simpa only [add_zero] using ht.const_add 1

theorem matchedPrice_rate (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (ha : 4 * α ≤ 1 + β) :
    (fun n => risk S n (matchedPrice α β n)) =Θ[atTop] fun n => risk S n 1 := by
  rw [tolerance_iff S (cost_near (matchedPrice_limit h hm ha))]
  simp only [matchedPrice_gap]
  exact (paired_tolerance h hm).2

private theorem matched_bounds {t u : ℝ} (ht : 0 < t) (hu : u ∈ Ioc (0 : ℝ) 1) :
    let r := (t + (t / u) * u) / (t / u + t)
    r ≤ 2 * u ∧ u ≤ r := by
  have hp := hu.1
  have hh : 0 < t / u + t := by positivity
  dsimp only
  rw [div_mul_cancel₀ _ hp.ne', div_le_iff₀ hh, le_div_iff₀ hh, mul_add, mul_add,
    mul_assoc 2 u, mul_div_cancel₀ _ hp.ne']
  constructor <;> linarith only [mul_le_of_le_one_left ht.le hu.2, mul_pos hp ht]

theorem matchedPrice_gain (h : PowerPanels S α β) (h' : PowerPanels T α β)
    (hm : ∀ i, S.m i = 1) (hm' : ∀ i, 2 ≤ T.m i) (ha : 4 * α ≤ 1 + β) :
    (fun n => risk T n (matchedPrice α β n) / risk S n (matchedPrice α β n)) =Θ[atTop]
      precisionRate (1 + β - 4 * α) := by
  have hc := cost_near (matchedPrice_limit h' hm' ha)
  apply ((power_prediction h' hm' hc).div (power_one h hm hc)).trans
  simp only [matchedPrice_gap]
  have ht := precisionRate_small (1 + β - 2 * α)
  have hu := precisionRate_small (1 + β - 4 * α)
  apply theta_bounds (a := 2) (b := 1) ?_ (.of_forall (precisionRate_nonneg _))
  · filter_upwards [ht, hu] with n hn hn'
    rw [one_mul]
    exact matched_bounds hn.1 hn'
  filter_upwards [ht, hu] with n hn hn'
  exact hn'.1.le.trans (matched_bounds hn.1 hn').2

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
