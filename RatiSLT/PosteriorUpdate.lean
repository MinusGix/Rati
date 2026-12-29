/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorL1
import RatiSLT.ProbeInformation
import RatiSLT.RecordAtom

/-! # The influence of one more binary observation

A bound common to all unit-bounded measurable payoffs. The right
side only uses posterior mean absolute deviation of the signal from
a reference value and the size of the new probe.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning MeasureTheory Set Filter Local
open scoped Topology

variable {d u v : ℝ} {b : Bool}

theorem choice_lower (hu : |u| ≤ 1) (b : Bool) : 1 - actionCap ≤ choice u b := by
  have h := (choice u).sum_eq_one
  rw [Fintype.sum_bool] at h
  cases b <;> linarith only [h, choice_le_cap hu true, choice_le_cap hu false]

theorem choice_distance (x y : ℝ) (b : Bool) :
    2 * |choice y b - choice x b| ≤ |y - x| := by
  have he (z : ℝ) : choice z true - choice z false = Real.tanh z := by
    simpa [ProbDist.expect, sign, sub_eq_add_neg] using expect_sign z
  have hs (z : ℝ) := (choice z).sum_eq_one
  simp only [Fintype.sum_bool] at hs
  rw [← abs_of_pos (zero_lt_two : (0 : ℝ) < 2), ← abs_mul]
  refine le_trans ?_ (tanh_lipschitz x y)
  cases b
  · rw [show 2 * (choice y false - choice x false) = -(Real.tanh y - Real.tanh x)
      by linarith [he x, he y, hs x, hs y], abs_neg]
  rw [show 2 * (choice y true - choice x true) = Real.tanh y - Real.tanh x
    by linarith [he x, he y, hs x, hs y]]

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g f F G : W → ℝ}

/-- Bayes update for a new observation. Neither the model nor the
reference signal needs to be correctly specified. -/
theorem posterior_update (hi : IntegrableOn F S μ) (hj : IntegrableOn G S μ)
    (hk : IntegrableOn (fun w => |f w - u| * F w) S μ)
    (hn : 0 ≤ᵐ[μ.restrict S] F) (hs : 0 < ∫ w in S, F w ∂μ) (ht : 0 < ∫ w in S, G w ∂μ)
    (he : ∀ w, G w = F w * choice (d * f w) b) (hu : |d * u| ≤ 1)
    (hg : AEStronglyMeasurable g (μ.restrict S)) (hb : ∀ᵐ w ∂μ.restrict S, |g w| ≤ 1) :
    |posteriorMean μ S g G - posteriorMean μ S g F| ≤
      |d| / (1 - actionCap) * posteriorMean μ S (fun w => |f w - u|) F := by
  let c := choice (d * u) b
  have hc : 0 < c := choice_pos _ _
  have hc' : 0 < 1 - actionCap := sub_pos.mpr actionCap_mem.2
  have hn' : 0 ≤ᵐ[μ.restrict S] G := hn.mono fun w hw => by
    rw [Pi.zero_apply, he]
    exact mul_nonneg hw (choice_pos _ _).le
  have hi' := hi.const_mul c
  have hs' : 0 < ∫ w in S, c * F w ∂μ := by
    rw [integral_const_mul]
    exact mul_pos hc hs
  have hh := posteriorMean_error hi' hj hn' hs' ht hg hb
  rw [posteriorMean_scale hc.ne', abs_sub_comm, integral_const_mul] at hh
  refine hh.trans ?_
  have h₁ : 2 * (∫ w in S, |c * F w - G w| ∂μ) ≤
      |d| * ∫ w in S, |f w - u| * F w ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono_ae ((hi'.sub hj).abs.const_mul _) (hk.const_mul _)
    filter_upwards [hn] with w hw
    change 0 ≤ F w at hw
    simp only [Pi.sub_apply, he, mul_comm (F w), ← sub_mul, abs_mul, abs_of_nonneg hw]
    rw [← mul_assoc, ← mul_assoc, abs_sub_comm c]
    apply mul_le_mul_of_nonneg_right _ hw
    simpa only [← mul_sub, abs_mul] using choice_distance (d * u) (d * f w) b
  refine (div_le_div_of_nonneg_right h₁ (mul_pos hc hs).le).trans ?_
  rw [posteriorMean, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _)
    (integral_nonneg_of_ae (hn.mono fun _ hw => mul_nonneg (abs_nonneg _) hw)))
    (mul_pos hc' hs) (mul_le_mul_of_nonneg_right (choice_lower hu b) hs.le)

end Rati.SLT.DiscountProbe
