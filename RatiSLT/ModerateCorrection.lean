/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ModerateReport
import RatiSLT.LocalLog
import RatiSLT.DirectLimit

/-! # The moving correction to direct and latent costs

The latent evidence correction is a log moment of the rescaled
direct posterior. A second bound evaluated at information divided
by log information controls its square, so the same moving normal
prediction works for the risk correction.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology
open ProbabilityTheory Observable

variable {D : Design} {a : (n : ℕ) → Fin n → Bool} {g : ℝ → ℝ}
  {f : ℕ → ℝ → ℝ} {q : ℝ}

namespace SublogScore

variable (h : SublogScore D a)
include h

theorem square_error :
    Tendsto (fun n => time (D n) * directCost (likelihood (D n) (a n)) -
      (1 + tilt (D n) (a n) ^ 2)) atTop (𝓝 0) := by
  simpa only [square_eq, normal_second] using h.report_zero Observable.square

theorem correction_error :
    Tendsto (fun n => evidenceCorrection (D n) (a n) - logShift (tilt (D n) (a n)))
      atTop (𝓝 0) := by
  simpa only [mul_zero, mul_sub, evidenceCorrection_eq, logShift] using
    (h.report_zero log_observable).const_mul 2

theorem direct_small :
    Tendsto (fun n => time (D n) * directCost (likelihood (D n) (a n)) /
      Real.log (time (D n))) atTop (𝓝 0) := by
  have hb := ((h.square_error.add_const 1).div_atTop h.log_top).add h.limit
  rw [add_zero] at hb
  refine hb.congr fun n => ?_
  rw [← add_div]
  ring

theorem log_direct :
    Tendsto (fun n => Real.log (time (D n)) * directCost (likelihood (D n) (a n)))
      atTop (𝓝 0) := by
  have he := (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero.comp h.grow
  simp only [Real.rpow_one, Real.rpow_ofNat] at he
  have hh := he.mul h.direct_small
  rw [mul_zero] at hh
  refine hh.congr fun n => ?_
  rw [Function.comp_apply]
  have ht := time_pos (D n)
  have hl := log_pos (D n)
  field_simp

theorem direct_zero :
    Tendsto (fun n => directCost (likelihood (D n) (a n))) atTop (𝓝 0) := by
  refine (h.log_direct.div_atTop h.log_top).congr fun n => ?_
  exact mul_div_cancel_left₀ _ (log_pos _).ne'

theorem correction_bound :
    ∀ᶠ n in atTop, |evidenceCorrection (D n) (a n)| ≤ 2 * Real.log (Real.log (time (D n))) := by
  filter_upwards [h.strength_top.eventually (eventually_ge_atTop 1),
    h.direct_small.eventually (ge_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp h.log_top).eventually
      (eventually_ge_atTop (Real.exp (1 / 2)))] with n hn hu hv
  have hl := log_pos (D n)
  have he : 1 ≤ time (D n) / Real.log (time (D n)) :=
    (one_le_div hl).mpr (Real.log_le_self (time_pos _).le)
  have hf := factor_lower (continuous_likelihood _ (a n)) (likelihood_pos (D n) _) he
  rw [Real.log_div (time_pos _).ne' hl.ne', div_mul_eq_mul_div] at hf
  rw [Function.comp_apply] at hv
  have hx : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp_iff.mpr (by norm_num)
  rw [evidenceCorrection, abs_le]
  constructor
  · linarith only [hv, factor_upper (h.bounded n) hn (a n)]
  linarith only [hf, hu, hx, hv]

theorem correction_square :
    Tendsto (fun n => evidenceCorrection (D n) (a n) ^ 2 / Real.log (time (D n)))
      atTop (𝓝 0) := by
  have he := ((isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero.comp
    h.log_top).const_mul (2 ^ 2)
  simp only [Real.rpow_one, Real.rpow_ofNat, Function.comp_apply, mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [h.correction_bound] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (log_pos _), abs_pow, ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hn _) (log_pos _).le

theorem correction_small :
    Tendsto (fun n => evidenceCorrection (D n) (a n) / Real.log (time (D n)))
      atTop (𝓝 0) := by
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.log_top).const_mul 2
  simp only [Function.comp_apply, id_eq, mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [h.correction_bound] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (log_pos _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (log_pos _).le

theorem factor_limit :
    Tendsto (fun n => 2 * factor (likelihood (D n) (a n)) / Real.log (time (D n)))
      atTop (𝓝 1) := by
  have hh := h.correction_small.const_sub 1
  rw [sub_zero] at hh
  refine hh.congr fun n => ?_
  rw [one_sub_div (log_pos _).ne', evidenceCorrection, sub_sub_cancel]

theorem latent_limit :
    Tendsto (fun n => Real.log (time (D n)) * latentCost (likelihood (D n) (a n)))
      atTop (𝓝 1) := by
  have he := (h.direct_zero.const_sub 1).div h.factor_limit one_ne_zero
  rw [sub_zero, div_one] at he
  refine he.congr fun n => ?_
  have hc := continuous_likelihood (D n) (a n)
  have hp := likelihood_pos (D n) (a n)
  rw [Pi.div_apply, ← factor_identity hc hp, div_div_eq_mul_div]
  have := factor_pos hc hp
  field_simp

theorem latent_zero :
    Tendsto (fun n => latentCost (likelihood (D n) (a n))) atTop (𝓝 0) := by
  refine (h.latent_limit.div_atTop h.log_top).congr fun n => ?_
  exact mul_div_cancel_left₀ _ (log_pos _).ne'

omit h in
private theorem identity {x l e d : ℝ} (hx : 0 < x) (he : (x - e) * l = 1 - d) :
    x * l * (e ^ 2 / x) - x * d * (e / x) - x * d = x * (x * l - 1) - e := by
  rw [mul_comm x l, mul_assoc, mul_div_cancel₀ _ hx.ne', mul_comm x d, mul_assoc d,
    mul_div_cancel₀ _ hx.ne']
  linear_combination -(e + x) * he

theorem risk_error :
    Tendsto (fun n => riskCorrection (D n) (a n) - logShift (tilt (D n) (a n)))
      atTop (𝓝 0) := by
  have he := (((h.latent_limit.mul h.correction_square).sub
    (h.log_direct.mul h.correction_small)).sub h.log_direct).add h.correction_error
  simp only [mul_zero, sub_zero, add_zero] at he
  refine he.congr fun n => ?_
  rw [identity (log_pos (D n)) (by
    rw [evidenceCorrection, sub_sub_cancel]
    exact factor_identity (continuous_likelihood _ _) (likelihood_pos _ _)), sub_add_sub_cancel]
  rfl

end SublogScore
end Rati.SLT.DiscountProbe.Local
