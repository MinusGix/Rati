/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductScale
import RatiSLT.ProbeDesign
import RatiSLT.SymmetricTilt

/-!
# An every-record upper bound for the product model's Bayes factor

On scales t ≤ δ with B δ² ≤ 1, the likelihood is within a fixed
factor of an exponential tilt. Symmetry removes the sign of the tilt.
This costs at most exp(1/2), uniformly in the observed actions.
-/

noncomputable section
namespace Rati.SLT.ProductModel

open MeasureTheory Set ScaleIdentity DiscountProbe

variable {I : Type*} [Fintype I] {d : I → ℝ} {δ t : ℝ}

private theorem exponential_mono (ht : 0 ≤ t) (hd : t ≤ δ) (s : ℝ) :
    (∫ x in unitInterval, Real.exp (s*t*x)) ≤ ∫ x in unitInterval, Real.exp (s*δ*x) := by
  have he (z : ℝ) : (∫ x in unitInterval, Real.exp (z*x)) =
      ∫ x in unitInterval, Real.cosh (z*x) := by
    simpa only [one_mul] using SymmetricTilt.even_integral z (f := fun _ => 1)
      continuous_const (fun _ => rfl)
  rw [he, he]
  refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc fun x _ => ?_
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg ht, abs_of_nonneg (ht.trans hd)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (abs_nonneg _)

theorem slice_near (hd : ∀ i, |d i| ≤ 1) (a : I → Bool)
    (hu : δ ≤ 1) (hb : strength d * δ ^ 2 ≤ 1) (ht : t ∈ Icc 0 δ) :
    slice (likelihood d a) t ≤ Real.exp (1/2) * slice (likelihood d a) δ := by
  let F := likelihood d a
  let s := score d 0 a
  have hc := continuous_likelihood d a
  have hp := likelihood_pos d a 0
  have hx (y : ℝ) (hy : y ∈ Icc 0 δ) (x : ℝ) (hx : x ∈ unitInterval) :
      0 ≤ divergence d 0 (y*x) ∧ divergence d 0 (y*x) ≤ 1/2 := by
    have h : |y*x| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_right hy.1 (abs_le.mpr hx)).trans hy.2
    have he := divergence_bounds hd (by simp : |(0 : ℝ)| ≤ 1) (h.trans hu)
    rw [sub_zero] at he
    have hk := curvature_pos
    have hB := strength_nonneg d
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    exact ⟨(by positivity : 0 ≤ curvature * strength d * (y*x)^2).trans he.1,
      he.2.trans (by linarith only [mul_le_mul_of_nonneg_left hs hB, hb])⟩
  have he (x : ℝ) :
      F x = F 0 * Real.exp (s*x - divergence d 0 x) := by
    have he := likelihood_ratio d a 0 x
    rw [sub_zero] at he
    exact ((div_eq_iff hp.ne').mp he).trans (mul_comm _ _)
  refine le_trans (b := F 0 * ∫ x in unitInterval, Real.exp (s*t*x)) ?_ ?_
  · rw [← integral_const_mul, slice]
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (hc.comp (by fun_prop)))
      (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc fun x hx' => ?_
    change F (t*x) ≤ _
    rw [he, mul_assoc s]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ (hx t ht x hx').1)) hp.le
  refine (mul_le_mul_of_nonneg_left (exponential_mono ht.1 ht.2 s) hp.le).trans ?_
  rw [← integral_const_mul, slice, ← integral_const_mul]
  refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc (continuous_const.mul (hc.comp (by fun_prop))))
    measurableSet_Icc fun x hx' => ?_
  change _ ≤ Real.exp _ * F (δ*x)
  rw [he (δ*x), mul_left_comm (Real.exp _), ← Real.exp_add, mul_assoc s]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp.le
  linarith only [(hx δ ⟨ht.1.trans ht.2, le_rfl⟩ x hx').2]

theorem probe_upper (hd : ∀ i, |d i| ≤ 1) (hB : 1 ≤ strength d) (a : I → Bool) :
    latent (likelihood d a) 1 ≤ (Real.log (strength d) / 2 + Real.exp (1/2)) *
      direct (likelihood d a) 1 := by
  have hp := zero_lt_one.trans_le hB
  have hδ : 0 < (Real.sqrt (strength d))⁻¹ := by positivity
  have hu : (Real.sqrt (strength d))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hB)
  have he : strength d * (Real.sqrt (strength d))⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  have h := evidence_upper (continuous_likelihood d a) (fun _ => (likelihood_pos _ _ _).le)
    hδ hu (Real.exp_pos _).le (fun _ ht => slice_near hd a hu he ht)
  rwa [Real.log_inv, Real.log_sqrt hp.le, neg_neg] at h

theorem scale_lower {F : ℝ → ℝ} (hF : Continuous F) (hf : ∀ x, 0 ≤ F x)
    {B : ℝ} (hB : 1 ≤ B) :
    Real.log B / 2 * direct F 1 - B / 2 * direct F (fun x => x ^ 2) ≤ latent F 1 := by
  have hp := zero_lt_one.trans_le hB
  have h := evidence_lower hF hf (by positivity : 0 < (Real.sqrt B)⁻¹)
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hB))
  rwa [Real.log_inv, Real.log_sqrt hp.le, neg_neg, inv_pow, Real.sq_sqrt hp.le, inv_inv] at h

end Rati.SLT.ProductModel
