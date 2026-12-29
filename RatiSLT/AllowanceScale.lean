/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SlowAllowance

/-! # Increasing confidence at a cost smaller than any prescribed divergence

Given E tending to infinity no faster than U, test at U log E.
This dominates every constant multiple of U eventually while
inflating the cost by a power of log E.
-/

noncomputable section
namespace Rati.SLT.ConfidenceRadius
open MeasureTheory Set Filter SingularLearningTheory Asymptotics Real
open scoped Topology

variable {l m c : ℝ} {T U C : ℕ → ℝ}
variable {V F G : ℕ → ℝ}
variable {H E : ℕ → ℝ}

def expanded (U E : ℕ → ℝ) (n : ℕ) := U n * log (E n)

variable (ht : Tendsto T atTop atTop) (hu : Moderate T U) (he : Tendsto E atTop atTop)
include hu he

theorem expanded_dominates (h : V =O[atTop] U) : V ≤ᶠ[atTop] expanded U E := by
  obtain ⟨b, hb⟩ := h.bound
  filter_upwards [hb, hu.grows.eventually (eventually_ge_atTop 0),
    (tendsto_log_atTop.comp he).eventually (eventually_ge_atTop b)] with n hn hp hm
  rw [Real.norm_of_nonneg hp] at hn
  unfold expanded
  rw [mul_comm]
  exact ((Real.le_norm_self _).trans hn).trans (mul_le_mul_of_nonneg_right hm hp)

include ht in
theorem Moderate.expand (h : E ≤ᶠ[atTop] U) : Moderate T (expanded U E) := by
  have hh : Tendsto (expanded U E) atTop atTop :=
    tendsto_atTop_mono' atTop (expanded_dominates hu he (isBigO_refl _ _)) hu.grows
  refine ⟨hh, ?_⟩
  have hs := hu.slow.const_mul 2
  rw [mul_zero] at hs
  refine squeeze_zero' ?_ ?_ hs
  · filter_upwards [ht.eventually (eventually_ge_atTop 1), hh.eventually (eventually_ge_atTop 1)]
      with n hn hm
    exact div_nonneg (log_nonneg hm) (log_nonneg hn)
  filter_upwards [ht.eventually (eventually_ge_atTop 1), hh.eventually (eventually_gt_atTop 0),
    hu.grows.eventually (eventually_gt_atTop 0), he.eventually (eventually_gt_atTop 0), h]
    with n hn hm hp he' h₁
  have hb : expanded U E n ≤ U n * U n :=
    mul_le_mul_of_nonneg_left ((log_le_self he'.le).trans h₁) hp.le
  have hl := log_le_log hm hb
  rw [log_mul hp.ne' hp.ne', ← two_mul] at hl
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl (log_nonneg hn)

theorem expanded_cost (C : ℕ → ℝ) (l m : ℝ) :
    cost C T l m (expanded U E) =o[atTop] (fun n => E n * cost C T l m U n) := by
  have hl : (fun n => log (E n) ^ (l / 2)) =o[atTop] E := by
    simpa only [Function.comp_def, rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (l / 2) one_pos).comp_tendsto he
  refine (hl.mul_isBigO (isBigO_refl _ _)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hu.grows.eventually (eventually_ge_atTop 0),
    he.eventually (eventually_ge_atTop 1)] with n hn hm
  rw [cost, cost, expanded, mul_rpow hn (log_nonneg hm)]
  ring

end Rati.SLT.ConfidenceRadius
