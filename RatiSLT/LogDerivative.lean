/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalLog
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # A differential equation for the Gaussian logarithmic correction

The derivative of g(z)/2 is the solution of u' = 1 - z u with
u(0) = 0. This form avoids differentiating log at the origin.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open Real

variable {z x : ℝ} {g : ℝ → ℝ}

def transform (g : ℝ → ℝ) (z : ℝ) := ∫ u, g u * LogScale.kernel z u

theorem Observable.derivative (h : Observable g) (h' : Observable (fun u => u * g u)) (z : ℝ) :
    HasDerivAt (transform g) (transform (fun u => u * g u) z) z := by
  let M := |z| + 1
  have hs : {y | |y| ≤ M} ∈ 𝓝 z :=
    (continuous_abs.tendsto z) (ge_mem_nhds (lt_add_one _))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y u => g u * LogScale.kernel y u)
    (F' := fun y u => u * g u * LogScale.kernel y u)
    hs (Eventually.of_forall fun y => (h.kernel (z := y) le_rfl).aestronglyMeasurable)
    (h.kernel le_rfl) (h'.kernel le_rfl).aestronglyMeasurable
    (ae_of_all _ fun u y hy => Observable.kernel_dom (g := fun u => u * g u) hy u)
    (h'.integrable M) (ae_of_all _ fun u y _ => ?_)).2
  have he := ((((hasDerivAt_id' y).mul_const u).sub_const (u ^ 2 / 2)).exp).const_mul (g u)
  convert he using 1
  · rfl
  unfold LogScale.kernel
  ring

theorem mass_deriv (z : ℝ) : HasDerivAt mass (z * mass z) z := by
  have h := ((((hasDerivAt_id' z).pow 2).div_const 2).exp).const_mul (√(2 * π))
  convert h using 1
  · rfl
  simp only [mass, Pi.pow_apply]
  norm_num
  ring

private theorem mul_log_bound (hu : 1 < |x|) : |log x| ≤ |x| := by
  rw [← log_abs, abs_of_nonneg (log_nonneg hu.le)]
  exact log_le_self (abs_nonneg _)

private theorem xlog_observable : Observable (fun u => u * log u) := by
  refine Observable.of_polynomial continuous_mul_log.measurable
    continuous_mul_log.integrableOn_Icc 2 (C := 1) fun u hu => ?_
  rw [one_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_log_bound hu) (abs_nonneg _)

private theorem xxlog_observable : Observable (fun u => u * (u * log u)) := by
  have h := continuous_id'.mul continuous_mul_log
  refine Observable.of_polynomial h.measurable h.integrableOn_Icc 3 (C := 1) fun u hu => ?_
  rw [one_mul, abs_mul, abs_mul, pow_succ', sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_log_bound hu) (abs_nonneg _))
    (abs_nonneg _)

private theorem integral_deriv_off_zero {f d : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ x, x ≠ 0 → HasDerivAt f (d x) x) (hf : Integrable f) (hi : Integrable d) :
    (∫ x, d x) = 0 := by
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x hx => hd x (ne_of_gt hx)) hi.integrableOn hf.integrableOn
  have hb := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := -1) (fun x hx => hd x (ne_of_lt (lt_of_le_of_lt hx neg_one_lt_zero)))
    hi.integrableOn hf.integrableOn
  have hl := integral_Iic_of_hasDerivAt_of_tendsto (a := 0) hc.continuousWithinAt
    (fun x hx => hd x (ne_of_lt hx)) hi.integrableOn hb
  have hr := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) hc.continuousWithinAt
    (fun x hx => hd x (ne_of_gt hx)) hi.integrableOn ht
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hi, compl_Ioi, hl, hr]
  ring

private theorem stein_log (z : ℝ) :
    transform (fun u => u * (u * log u)) z =
      transform log z + mass z + z * transform (fun u => u * log u) z := by
  let f := fun u => u * log u * LogScale.kernel z u
  let d := fun u => (log u * LogScale.kernel z u + LogScale.kernel z u) +
    z * f u - u * (u * log u) * LogScale.kernel z u
  have hc : Continuous f := continuous_mul_log.mul (LogScale.continuous_kernel _)
  have hd (u : ℝ) (hu : u ≠ 0) : HasDerivAt f (d u) u := by
    have ht := (Real.hasDerivAt_mul_log hu).mul
      (((hasDerivAt_id' u).const_mul z).sub (((hasDerivAt_id' u).pow 2).div_const 2) |>.exp)
    convert ht using 1
    · rfl
    simp only [d, f, LogScale.kernel, Pi.pow_apply]
    norm_num
    ring
  have h₀ : Integrable (LogScale.kernel z) := by
    simpa only [Pi.one_apply, one_mul] using kernel_integrable (z := z) le_rfl
      (g := 1) measurable_const (fun u => by simp [sq_nonneg])
  have hm : (∫ u, LogScale.kernel z u) = mass z := by
    simpa only [Pi.one_apply, one_mul, integral_const, probReal_univ, one_smul, mul_one] using
      kernel_integral_eq z 1
  have hf : Integrable f := xlog_observable.kernel (z := z) le_rfl
  have h₁ := log_observable.kernel (z := z) le_rfl
  have h₂ := xxlog_observable.kernel (z := z) le_rfl
  have ha : Integrable (fun u => log u * LogScale.kernel z u + LogScale.kernel z u) := h₁.add h₀
  have hb : Integrable (fun u => (log u * LogScale.kernel z u + LogScale.kernel z u) +
    z * f u) := ha.add (hf.const_mul z)
  have he := integral_deriv_off_zero (d := d) hc hd hf (hb.sub h₂)
  unfold d at he
  rw [integral_sub hb h₂, integral_add ha (hf.const_mul z), integral_add h₁ h₀,
    integral_const_mul, hm, sub_eq_zero] at he
  exact he.symm

private def logNumerator (z : ℝ) :=
  transform (fun u => u * log u) z - z * transform log z

def logSlope (z : ℝ) := logNumerator z / mass z

private theorem numerator_deriv (z : ℝ) : HasDerivAt logNumerator (mass z) z := by
  have h := (xlog_observable.derivative xxlog_observable z).sub
    ((hasDerivAt_id' z).mul (log_observable.derivative xlog_observable z))
  rw [stein_log] at h
  convert h using 1
  · rfl
  ring

theorem logSlope_deriv (z : ℝ) : HasDerivAt logSlope (1 - z * logSlope z) z := by
  have h := (numerator_deriv z).div (mass_deriv z) (mass_pos _).ne'
  convert h using 1
  · rfl
  unfold logSlope
  field_simp [(mass_pos z).ne']

theorem logSlope_zero : logSlope 0 = 0 := by
  let f := fun u => u * log u * LogScale.kernel 0 u
  have he : (∫ u, f u) = 0 := by
    have h := integral_neg_eq_self f volume
    have hf (u) : f (-u) = -f u := by simp [f, Real.log_neg_eq_log, LogScale.kernel]
    simp_rw [hf, integral_neg] at h
    linarith only [h]
  rw [logSlope, logNumerator, zero_mul, sub_zero, transform]
  exact (congrArg (fun a => a / mass 0) he).trans (zero_div _)

theorem logShift_deriv (z : ℝ) : HasDerivAt logShift (2 * logSlope z) z := by
  have he : logShift = fun x => 2 * (transform log x / mass x) := by
    ext x
    rw [logShift, transform, kernel_integral_eq, mul_div_cancel_left₀ _ (mass_pos _).ne']
  rw [he]
  have h := ((log_observable.derivative xlog_observable z).div
    (mass_deriv z) (mass_pos _).ne').const_mul 2
  convert h using 1
  unfold logSlope logNumerator
  field_simp [(mass_pos z).ne']

end Rati.SLT.DiscountProbe.Local
