/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GaussianTilt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Uniform mixtures on a logarithmic scale

A continuum of likelihood ratios with density proportional to
1 / u. An upper bound will couple the mass near zero with the
width of the peak in local Gaussian coordinates.
-/

noncomputable section
namespace Rati.SLT.LogTilt

open MeasureTheory Set Filter
open scoped Topology

variable {l r z t y k u c : ℝ} {f g : ℝ → ℝ}

def mean (l r : ℝ) (f : ℝ → ℝ) :=
  (∫ u in l..r, f u / u) / (Real.log r - Real.log l)

theorem integrable (hl : 0 < l) (hr : l < r) (hf : Continuous f) :
    IntervalIntegrable (fun u => f u / u) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hr.le]
  exact hf.continuousOn.div continuousOn_id fun _ hu => (hl.trans_le hu.1).ne'

theorem mean_nonneg (hl : 0 < l) (hr : l < r) (hf : ∀ u, 0 ≤ f u) : 0 ≤ mean l r f :=
  div_nonneg (intervalIntegral.integral_nonneg hr.le fun _ hu =>
    div_nonneg (hf _) (hl.le.trans hu.1)) (sub_nonneg.mpr (Real.log_le_log hl hr.le))

theorem mono (hl : 0 < l) (hr : l < r) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u ∈ Icc l r, f u ≤ g u) : mean l r f ≤ mean l r g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hr.le
    (integrable hl hr hf) (integrable hl hr hg) fun u hu =>
      div_le_div_of_nonneg_right (h u hu) (hl.le.trans hu.1))
    (sub_nonneg.mpr (Real.log_le_log hl hr.le))

theorem integral_const (hl : 0 < l) (hr : l < r) (c : ℝ) :
    (∫ u in l..r, c / u) = c * (Real.log r - Real.log l) := by
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv (by simp [uIcc_of_le hr.le, hl.not_ge]),
    Real.log_div (hl.trans hr).ne' hl.ne']

theorem mean_const (hl : 0 < l) (hr : l < r) (c : ℝ) : mean l r (fun _ => c) = c := by
  rw [mean, integral_const hl hr, mul_div_cancel_right₀ _ (sub_pos.mpr
    (Real.log_lt_log hl hr)).ne']

theorem linear (hl : 0 < l) (hr : l < r) (hf : Continuous f) (hg : Continuous g)
    (b c : ℝ) : mean l r (fun u => b * f u + c * g u) = b * mean l r f + c * mean l r g := by
  have h₁ := (integrable hl hr hf).const_mul b
  have h₂ := (integrable hl hr hg).const_mul c
  simp only [mean, add_div, mul_div_assoc]
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, add_div, mul_div_assoc, mul_div_assoc]

theorem scale (b : ℝ) : mean l r (fun u => b * f u) = b * mean l r f := by
  simp only [mean, mul_div_assoc, intervalIntegral.integral_const_mul]

private theorem exp_sub_one (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  linarith only [he]

/-- The subtraction of one controls the lower end of the logarithmic
mixture. At the peak the width in y is bounded independently of z. -/
theorem peak (hz : 0 < z) (hy : 0 ≤ y) :
    Real.exp (z * y - y ^ 2 / 2) ≤
      1 + (16 * Real.exp (z ^ 2 / 2) / z) * y *
        Real.exp (-(1 / 4) * (y - z) ^ 2) := by
  let x := z * y - y ^ 2 / 2
  let b := (y - z) ^ 2 / 4
  have he : (16 * Real.exp (z ^ 2 / 2) / z) * y * Real.exp (-(1 / 4) * (y - z) ^ 2) =
      (16 * y * Real.exp b / z) * Real.exp x := by
    rw [show (16 * y * Real.exp b / z) * Real.exp x =
      16 * y / z * (Real.exp b * Real.exp x) by ring,
      show (16 * Real.exp (z ^ 2 / 2) / z) * y * Real.exp (-(1 / 4) * (y - z) ^ 2) =
        16 * y / z * (Real.exp (z ^ 2 / 2) * Real.exp (-(1 / 4) * (y - z) ^ 2)) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    unfold b x
    ring
  rw [he, ← sub_le_iff_le_add']
  rcases le_total (z / 2) y with h | h
  · refine (sub_le_self _ zero_le_one).trans (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
    rw [le_div_iff₀ hz, one_mul]
    exact (by linarith only [h, hz] : z ≤ 16 * y).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp (by unfold b; positivity)))
  refine (exp_sub_one x).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le)
  have hb : z ^ 2 / 16 ≤ Real.exp b := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ z / 2)
      (by linarith only [h] : z / 2 ≤ z - y) 2
    unfold b
    linarith only [hh]
  unfold x
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [le_div_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_right hb hy]

def mass := Real.sqrt (Real.pi / (1 / 4))

theorem mass_pos : 0 < mass := by unfold mass; positivity

private theorem gaussian (hr : l < r) (ht : 0 < t) (z : ℝ) :
    t * (∫ u in l..r, Real.exp (-(1 / 4) * (t * u - z) ^ 2)) ≤ mass := by
  let g := fun x : ℝ => Real.exp (-(1 / 4) * x ^ 2)
  have hi : Integrable g := integrable_exp_neg_mul_sq (by norm_num)
  rw [intervalIntegral.mul_integral_comp_mul_left (f := fun x => g (x - z)),
    intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hr.le ht.le)]
  refine (setIntegral_le_integral (hi.comp_sub_right z) (Eventually.of_forall
    fun _ => (Real.exp_pos _).le)).trans_eq ?_
  rw [integral_sub_right_eq_self g, integral_gaussian]
  rfl

/-- A logarithmic prior offsets the exponential likelihood peak
by both the log range and the standardized height. -/
theorem mean_peak (hl : 0 < l) (hr : l < r) (ht : 0 < t) (hz : 0 < z) :
    mean l r (fun u => Real.exp (z * (t * u) - (t * u) ^ 2 / 2)) ≤
      1 + 16 * mass * Real.exp (z ^ 2 / 2) / (z * (Real.log r - Real.log l)) := by
  let g := fun u : ℝ => Real.exp (-(1 / 4) * (t * u - z) ^ 2)
  let C := 16 * Real.exp (z ^ 2 / 2) / z
  have hc : 0 < C := by unfold C; positivity
  have ha : 0 < Real.log r - Real.log l := sub_pos.mpr (Real.log_lt_log hl hr)
  have hi : IntervalIntegrable g volume l r := (by unfold g; fun_prop :
    Continuous g).intervalIntegrable _ _
  have hj := integrable hl hr (continuous_const (y := (1 : ℝ)))
  rw [mean, div_le_iff₀ ha]
  refine (intervalIntegral.integral_mono_on hr.le (integrable hl hr (by fun_prop))
    (hj.add (hi.const_mul (C * t))) ?_).trans ?_
  swap
  · rw [intervalIntegral.integral_add hj (hi.const_mul (C * t)), integral_const hl hr,
      intervalIntegral.integral_const_mul, mul_assoc C]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gaussian hr ht z) hc.le)).trans_eq ?_
    unfold C
    field_simp
  intro u hu
  have hu' := hl.trans_le hu.1
  change _ ≤ 1 / u + C * t * g u
  rw [div_le_iff₀ hu', add_mul, div_mul_cancel₀ _ hu'.ne']
  refine (peak hz (mul_pos ht hu').le).trans_eq ?_
  change 1 + C * (t * u) * g u = _
  ring

theorem upper (hl : 0 < l) (hr : l < r) (ht : 0 < t) (hz : 0 < z)
    (hf : Continuous f)
    (h : ∀ u ∈ Icc l r, f u ≤ Real.exp (z * (t * u) - (t * u) ^ 2 / 2 + c)) :
    mean l r f ≤ Real.exp c *
      (1 + 16 * mass * Real.exp (z ^ 2 / 2) / (z * (Real.log r - Real.log l))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_peak hl hr ht hz) (Real.exp_pos c).le)
  rw [← scale]
  exact mono hl hr hf (by fun_prop) fun u hu => by
    rw [← Real.exp_add, add_comm]
    exact h u hu

/-- One unit of standardized width suffices to witness a high
mixture value. Only that interval needs a likelihood lower bound. -/
theorem lower (hl : 0 < l) (hr : l < r) (ht : 0 < t) (hz : 0 < z)
    (hf : Continuous f) (hp : ∀ u, 0 ≤ f u)
    (ha : l * t ≤ z) (hb : z + 1 ≤ r * t)
    (h : ∀ u ∈ Icc (z / t) ((z + 1) / t),
      Real.exp (z * (t * u) - (t * u) ^ 2 / 2) ≤ f u) :
    Real.exp (z ^ 2 / 2 - 1 / 2) / ((z + 1) * (Real.log r - Real.log l)) ≤
      mean l r f := by
  let b := Real.exp (z ^ 2 / 2 - 1 / 2)
  let C := b * t / (z + 1)
  have he : z / t ≤ (z + 1) / t := div_le_div_of_nonneg_right (lt_add_one _).le ht.le
  have hi : IntervalIntegrable (fun u => f u / u) volume (z / t) ((z + 1) / t) :=
    integrable (div_pos hz ht) (div_lt_div_of_pos_right (lt_add_one _) ht) hf
  rw [mean, ← div_div]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr (Real.log_lt_log hl hr)).le
  refine le_trans ?_ (intervalIntegral.integral_mono_interval ((le_div_iff₀ ht).mpr ha)
    he ((div_le_iff₀ ht).mpr hb) ?_ (integrable hl hr hf))
  · refine le_trans ?_ (intervalIntegral.integral_mono_on he
      (intervalIntegrable_const (c := C)) hi ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold C b
      exact le_of_eq (by field_simp; ring)
    intro u hu
    have h₁ := (le_div_iff₀ ht).mp hu.2
    have h₂ := (div_le_iff₀ ht).mp hu.1
    have h₃ : b ≤ f u := by
      refine le_trans (Real.exp_le_exp.mpr ?_) (h u hu)
      linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁), h₁]
    rw [le_div_iff₀ ((div_pos hz ht).trans_le hu.1)]
    refine le_trans ?_ h₃
    unfold C
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (by unfold b; positivity : 0 ≤ b)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact div_nonneg (hp u) (hl.trans hu.1).le

end Rati.SLT.LogTilt
