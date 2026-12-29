/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorContinuity
import Mathlib.Analysis.Calculus.DSlope

/-! # Nonuniform priors and general signed payoffs

The density w may vanish on parts of the reward interval. A positive
value at zero suffices for the posterior denominators in the limit.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}

/-- w is a prior density relative to Lebesgue measure on [-1,1].
The likelihood F acts on reward, possibly after integrating out
the independent amplitude of a product signal. -/
def rewardMean (w F g : ℝ → ℝ) :=
  posteriorMean volume unitInterval g (fun x => w x * F x)

theorem rewardMean_eq (hw : Continuous w) (hn : ∀ x ∈ unitInterval, 0 ≤ w x) (F g : ℝ → ℝ) :
    rewardMean w F g = posteriorMean (weightedPrior volume w) unitInterval g F := by
  have he (f : ℝ → ℝ) : (∫ x in unitInterval, f x ∂weightedPrior volume w) =
      ∫ x in unitInterval, w x * f x := by
    rw [weightedPrior, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun x => ENNReal.ofReal (w x)) hw.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => by
      simp only [ENNReal.toReal_ofReal (hn x hx), smul_eq_mul]
  simp only [rewardMean, posteriorMean, he, mul_left_comm]

theorem rewardMean_direct (hc : Continuous F) (hp : ∀ x, 0 < F x) (w g : ℝ → ℝ) :
    rewardMean w F g = directMean F (fun x => g x * w x) / directMean F w := by
  rw [directMean, directMean, div_div_div_cancel_right₀ (direct_pos hc hp).ne']
  simp only [rewardMean, posteriorMean, direct, mul_assoc,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem rewardMean_latent (hc : Continuous F) (hp : ∀ x, 0 < F x) (w g : ℝ → ℝ) :
    rewardMean w (slice F) g = latentMean F (fun x => g x * w x) / latentMean F w := by
  rw [latentMean_eq, latentMean_eq]
  exact rewardMean_direct (continuous_slice hc) (slice_positive hc hp) w g

/-- The continuous extension at zero is supplied by the derivative. -/
def centeredSlope (w g : ℝ → ℝ) (x : ℝ) := dslope g 0 x * w x

theorem continuous_origin_slope (hg : Continuous g) (hd : DifferentiableAt ℝ g 0) :
    Continuous (dslope g 0) := by
  exact continuous_iff_continuousAt.mpr fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.mpr hd
    exact (continuousAt_dslope_of_ne hx).mpr hg.continuousAt

theorem centeredSlope_continuous (hw : Continuous w) (hg : Continuous g)
    (hd : DifferentiableAt ℝ g 0) : Continuous (centeredSlope w g) :=
  (continuous_origin_slope hg hd).mul hw

theorem centeredSlope_mul (w g : ℝ → ℝ) (x : ℝ) :
    x * centeredSlope w g x = g x * w x - g 0 * w x := by
  have he := sub_smul_dslope g 0 x
  rw [sub_zero, smul_eq_mul] at he
  rw [centeredSlope, ← mul_assoc, he, sub_mul]

theorem centeredSlope_id (w : ℝ → ℝ) : centeredSlope w id = w := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [centeredSlope, dslope_same]
  apply mul_left_cancel₀ hx
  simp only [centeredSlope_mul, id_eq, zero_mul, sub_zero]

theorem latent_centered (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (hw : Continuous w) (hg : Continuous g) (hn : latentMean F w ≠ 0) :
    rewardMean w (slice F) g - g 0 =
      latentMean F (fun x => x * centeredSlope w g x) / latentMean F w := by
  have hgw : Continuous (fun x => g x * w x) := hg.mul hw
  have h₀ : Continuous (fun x => g 0 * w x) := continuous_const.mul hw
  simp only [rewardMean_latent hc hp, centeredSlope_mul, latentMean_eq,
    directMean_sub (continuous_slice hc) hgw h₀, directMean_mul _ w (g 0), sub_div]
  rw [latentMean_eq] at hn
  rw [mul_div_cancel_right₀ _ hn]

end Rati.SLT.ProductModel
