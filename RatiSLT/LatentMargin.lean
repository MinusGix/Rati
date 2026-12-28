/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeOscillation

/-! # Resolving the endpoint of the latent price window

Keeping the moving log moment in the denominator yields a relative
approximation with polynomial accuracy. At the lowest possible
first correction the next term has a definite sign.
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

theorem weighted_correction (hq : q < 1) :
    Tendsto (fun n => time (D n) ^ q *
      (evidenceCorrection (D n) (a n) - logShift (tilt (D n) (a n)))) atTop (𝓝 0) := by
  have he := (h.report_limit (f := fun _ => Real.log) log_observable
    (fun _ => Real.measurable_log) (fun _ _ => le_rfl) hq).const_mul 2
  rw [mul_zero] at he
  refine he.congr fun n => ?_
  rw [evidenceCorrection_eq, logShift, ← mul_sub, mul_left_comm]

theorem weighted_direct (hq : q < 1) :
    Tendsto (fun n => time (D n) ^ q * directCost (likelihood (D n) (a n))) atTop (𝓝 0) := by
  have he := ((isLittleO_log_rpow_atTop (sub_pos.mpr hq)).tendsto_div_nhds_zero.comp
    h.grow).mul h.direct_small
  rw [mul_zero] at he
  refine he.congr fun n => ?_
  have ht := time_pos (D n)
  have hl := log_pos (D n)
  rw [Function.comp_apply, Real.rpow_sub ht, Real.rpow_one]
  field_simp

theorem relative_error (hq : q < 1) :
    Tendsto (fun n => time (D n) ^ q *
      ((Real.log (time (D n)) - logShift (tilt (D n) (a n))) *
        latentCost (likelihood (D n) (a n)) - 1)) atTop (𝓝 0) := by
  have he := ((h.weighted_correction hq).mul h.latent_zero).sub (h.weighted_direct hq)
  rw [mul_zero, sub_zero] at he
  refine he.congr fun n => ?_
  have hh := factor_identity (continuous_likelihood (D n) (a n)) (likelihood_pos _ _)
  rw [evidenceCorrection]
  linear_combination -(time (D n) ^ q) * hh

theorem log_relative_error (p : ℝ) :
    Tendsto (fun n => Real.log (time (D n)) ^ p *
      ((Real.log (time (D n)) - logShift (tilt (D n) (a n))) *
        latentCost (likelihood (D n) (a n)) - 1)) atTop (𝓝 0) := by
  have he := ((isLittleO_log_rpow_rpow_atTop p
    (show (0 : ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp h.grow).mul
      (h.relative_error (by norm_num : (1 : ℝ)/2 < 1))
  rw [mul_zero] at he
  refine he.congr fun n => ?_
  rw [Function.comp_apply, ← mul_assoc, div_mul_cancel₀ _
    (Real.rpow_pos_of_pos (time_pos _) _).ne']

omit h in
theorem logShift_neg : logShift 0 < 0 := by
  rw [logShift_zero]
  linarith only [Real.one_half_lt_eulerMascheroniConstant,
    Real.log_pos (by norm_num : (1 : ℝ) < 2)]

omit h in
private theorem endpoint_algebra {x u a b : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (hb : b < 0) (ha : b ≤ a) (he : -(b ^ 2) < x ^ 2 * ((x - a) * u - 1)) :
    b < x * (x * u - 1) := by
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr (hb.trans hx))).mp
  linarith only [he, mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg x) hu)]

theorem latent_strict :
    ∀ᶠ n in atTop, logShift 0 < riskCorrection (D n) (a n) := by
  have he := h.log_relative_error 2
  simp only [Real.rpow_ofNat] at he
  filter_upwards [he.eventually (lt_mem_nhds (neg_neg_of_pos
    (sq_pos_of_ne_zero logShift_neg.ne)))] with n hn
  exact endpoint_algebra (log_pos _) (latentCost_pos (continuous_likelihood _ _)
    (likelihood_pos _ _)).le logShift_neg (logShift_report.minimum _) hn

end SublogScore
end Rati.SLT.DiscountProbe.Local
