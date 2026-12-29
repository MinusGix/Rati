/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductLoss

/-! # Exact integration of a signed observable under a product likelihood

For an observable x h(x), twice its latent integral is a direct
integral of the part of a primitive lying outside the observed
signal. The identity holds for any continuous likelihood and h.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}

/-- Integrate the odd part of h between zero and the signed signal.
The result is even. -/
def fiberPrimitive (h : ℝ → ℝ) (x : ℝ) :=
  (∫ u in (0 : ℝ)..x, h u) + ∫ u in (0 : ℝ)..-x, h u

theorem fiberPrimitive_even (h : ℝ → ℝ) (x : ℝ) :
    fiberPrimitive h (-x) = fiberPrimitive h x := by
  rw [fiberPrimitive, fiberPrimitive, neg_neg, add_comm]

theorem fiberPrimitive_zero (h : ℝ → ℝ) : fiberPrimitive h 0 = 0 := by
  simp [fiberPrimitive]

theorem fiberPrimitive_eq (hh : Continuous h) (x : ℝ) :
    fiberPrimitive h x = ∫ u in (0 : ℝ)..x, h u - h (-u) := by
  have hc : Continuous (fun u => h (-u)) := hh.comp continuous_neg
  rw [fiberPrimitive, intervalIntegral.integral_sub (hh.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm (-x) 0,
    sub_eq_add_neg]

theorem fiberPrimitive_deriv (hh : Continuous h) (x : ℝ) :
    HasDerivAt (fiberPrimitive h) (h x - h (-x)) x := by
  have hc : Continuous (fun u => h u - h (-u)) := hh.sub (hh.comp continuous_neg)
  rw [show fiberPrimitive h = _ from funext (fiberPrimitive_eq hh)]
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem fiberPrimitive_continuous (hh : Continuous h) : Continuous (fiberPrimitive h) :=
  continuous_iff_continuousAt.mpr fun x => (fiberPrimitive_deriv hh x).continuousAt

theorem unit_reflect (g : ℝ → ℝ) :
    (∫ x in unitInterval, g (-x)) = ∫ x in unitInterval, g x := by
  rw [unitInterval, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_neg, neg_neg]

private theorem paired_integral (hF : Continuous F) (hh : Continuous h) :
    (∫ x in unitInterval, x * h x * slice F x + fiberPrimitive h x * F x) =
      fiberPrimitive h 1 * ∫ x in unitInterval, F x := by
  let G := fun x => x * h x * slice F x + fiberPrimitive h x * F x
  have hc : Continuous G := by
    have hs := continuous_slice hF
    have hp := fiberPrimitive_continuous hh
    unfold G
    fun_prop
  have hd (x : ℝ) : HasDerivAt (fun t => fiberPrimitive h t * primitive F t)
      (G x + G (-x)) x := by
    convert (fiberPrimitive_deriv hh x).mul (primitive_deriv hF x) using 1
    simp only [G, primitive, fiberPrimitive_even, slice_even]
    ring
  have hg : Continuous (fun x => G x + G (-x)) := hc.add (hc.comp continuous_neg)
  have hi : (∫ x in (-1 : ℝ)..1, G x + G (-x)) =
      fiberPrimitive h 1 * primitive F 1 - fiberPrimitive h (-1) * primitive F (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, fiberPrimitive_even, primitive, primitive, slice_even,
    one_mul, neg_one_mul] at hi
  have hs : slice F 1 = ∫ x in unitInterval, F x := by simp [slice, unitInterval]
  have hj : Continuous (fun u => G (-u)) := hc.comp continuous_neg
  rw [integral_add hc.integrableOn_Icc hj.integrableOn_Icc,
    unit_reflect G, hs] at hi
  change (∫ x in unitInterval, G x) = _
  linarith only [hi]

theorem fiber_identity (hF : Continuous F) (hh : Continuous h) :
    2 * latent F (fun x => x * h x) + direct F (fiberPrimitive h) =
      fiberPrimitive h 1 * direct F 1 := by
  have hi := paired_integral hF hh
  have hs := continuous_slice hF
  have hu : Continuous (fun x => x * h x * slice F x) := by fun_prop
  have hv : Continuous (fun x => fiberPrimitive h x * F x) :=
    (fiberPrimitive_continuous hh).mul hF
  rw [integral_add hu.integrableOn_Icc hv.integrableOn_Icc] at hi
  simp only [latent, direct, Pi.one_apply, one_mul]
  linarith only [hi]

/-- Expectation under the direct posterior with its uniform reward prior. -/
def directMean (F g : ℝ → ℝ) := direct F g / direct F 1

/-- Expectation under the latent posterior with its uniform reward prior. -/
def latentMean (F g : ℝ → ℝ) := latent F g / latent F 1

theorem directMean_eq (F g : ℝ → ℝ) :
    directMean F g = posteriorMean volume unitInterval g F := by
  simp only [directMean, direct, posteriorMean, Pi.one_apply, one_mul,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem latentMean_eq (F g : ℝ → ℝ) :
    latentMean F g = directMean (slice F) g := by
  rw [directMean_eq]
  simp only [latentMean, latent, posteriorMean, Pi.one_apply, one_mul,
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]

theorem fiber_posterior (hF : Continuous F) (hp : ∀ x, 0 < F x) (hh : Continuous h) :
    2 * factor F * latentMean F (fun x => x * h x) =
      fiberPrimitive h 1 - directMean F (fiberPrimitive h) := by
  have hd := direct_pos hF hp
  have hl := latent_pos hF hp
  rw [factor, latentMean, directMean]
  field_simp
  linarith only [fiber_identity hF hh]

end Rati.SLT.ProductModel
