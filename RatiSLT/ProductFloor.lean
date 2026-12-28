/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductOdds

/-! # A sharp lower bound for the latent reward cost on every record

With signal xy, the part of the likelihood weighted by 1 - (xy)²
controls the slice near zero and integrates to twice the latent
squared reward numerator under the direct prior.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set ScaleIdentity DiscountProbe

variable {F : ℝ → ℝ} {I : Type*} [Fintype I] {d : I → ℝ}

private def residual (F : ℝ → ℝ) (x : ℝ) := max (1 - x ^ 2) 0 * F x

private theorem continuous_residual (hc : Continuous F) : Continuous (residual F) := by
  unfold residual
  fun_prop

private theorem residual_nonneg (hp : ∀ x, 0 ≤ F x) (x : ℝ) : 0 ≤ residual F x :=
  mul_nonneg (le_max_right _ _) (hp _)

private theorem residual_direct (hc : Continuous F) :
    direct (residual F) 1 = 2 * latent F (fun x => x ^ 2) := by
  rw [eq_sub_iff_add_eq'.mpr (square_identity hc)]
  have hi : IntegrableOn (fun x => x ^ 2 * F x) unitInterval :=
    (show Continuous (fun x => x ^ 2 * F x) by fun_prop).integrableOn_Icc
  simp only [direct, Pi.one_apply, one_mul, ← sub_div, ← integral_sub hc.integrableOn_Icc hi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hl : x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
  rw [residual, max_eq_left (sub_nonneg.mpr hl), sub_mul, one_mul]

private theorem residual_slice (hc : Continuous F) (hp : ∀ x, 0 ≤ F x) (x : ℝ) :
    (1 - x ^ 2) * slice F x ≤ slice (residual F) x := by
  rw [slice, slice, ← integral_const_mul]
  refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc ((continuous_residual hc).comp (by fun_prop)))
    measurableSet_Icc fun y hy => ?_
  apply mul_le_mul_of_nonneg_right _ (hp _)
  refine le_max_of_le_left (sub_le_sub_left ?_ _)
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) 2)

private theorem residual_latent (hc : Continuous F) (hp : ∀ x, 0 ≤ F x) :
    latent F 1 - latent F (fun x => x ^ 2) ≤ latent (residual F) 1 := by
  have hi := continuous_slice hc
  have hj : IntegrableOn (fun x => x ^ 2 * slice F x) unitInterval :=
    ((continuous_id'.pow 2).mul hi).integrableOn_Icc
  simp only [latent, Pi.one_apply, one_mul, ← sub_div, ← integral_sub hi.integrableOn_Icc hj]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine setIntegral_mono_on (hi.integrableOn_Icc.sub hj)
    (continuous_slice (continuous_residual hc)).integrableOn_Icc measurableSet_Icc fun x _ => ?_
  simpa only [sub_mul, one_mul] using residual_slice hc hp x

theorem latent_floor {δ C : ℝ} (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (hδ : 0 < δ) (hu : δ ^ 2 ≤ 1 / 2) (hC : 0 ≤ C)
    (hn : ∀ t ∈ Icc 0 δ, slice F t ≤ C * slice F δ) :
    1 ≤ (1 + 2 * (-Real.log δ + 2 * C)) * latentCost F := by
  have hf (x) := (hp x).le
  have hd : δ ≤ 1 := by nlinarith only [hu]
  have he (t : ℝ) : slice (residual F) t ≤ slice F t := by
    refine setIntegral_mono_on (Continuous.integrableOn_Icc
      ((continuous_residual hc).comp (by fun_prop)))
      (Continuous.integrableOn_Icc (hc.comp (by fun_prop))) measurableSet_Icc fun y _ => ?_
    exact mul_le_of_le_one_left (hf _) (max_le (sub_le_self _ (sq_nonneg _)) zero_le_one)
  have hh : slice F δ ≤ 2 * slice (residual F) δ := by
    have hs : 0 ≤ slice F δ := integral_nonneg fun _ => hf _
    linarith only [residual_slice hc hf δ, mul_le_mul_of_nonneg_right hu hs]
  have h := evidence_upper (continuous_residual hc) (residual_nonneg hf) hδ hd
    (show 0 ≤ 2 * C by positivity) (fun t ht => (he t).trans ((hn t ht).trans
      ((mul_le_mul_of_nonneg_left hh hC).trans_eq (by ring))))
  rw [residual_direct hc] at h
  rw [latentCost, ← mul_div_assoc, one_le_div (latent_pos hc hp)]
  linarith only [residual_latent hc hf, h]

/-- Uniform lower bound, including records selected for extreme scores.
The coefficient in front of log t is one. -/
theorem probe_floor (hd : ∀ i, |d i| ≤ 1) (a : I → Bool) :
    1 ≤ (1 + Real.log (2 + strength d) + 4 * Real.exp (1/2)) *
      latentCost (likelihood d a) := by
  let t := 2 + strength d
  have ht : 2 ≤ t := le_add_of_nonneg_right (strength_nonneg d)
  have hp : 0 < t := zero_lt_two.trans_le ht
  have he : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, Real.sq_sqrt hp.le]
  have hu : (Real.sqrt t)⁻¹ ^ 2 ≤ 1 / 2 := by
    rw [he, ← one_div]
    exact one_div_le_one_div_of_le zero_lt_two ht
  have hδ : 0 < (Real.sqrt t)⁻¹ := by positivity
  have hv : (Real.sqrt t)⁻¹ ≤ 1 := by nlinarith only [hu]
  have hb : strength d * (Real.sqrt t)⁻¹ ^ 2 ≤ 1 := by
    rw [he, ← div_eq_mul_inv, div_le_one hp]
    exact le_add_of_nonneg_left zero_le_two
  have h := latent_floor (continuous_likelihood d a) (likelihood_pos d a) hδ hu
    (Real.exp_pos _).le (fun _ hh => slice_near hd a hv hb hh)
  rw [Real.log_inv, Real.log_sqrt hp.le, neg_neg] at h
  convert h using 2
  unfold t
  ring

end Rati.SLT.ProductModel
