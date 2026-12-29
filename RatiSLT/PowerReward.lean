/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PowerMeasure
import RatiSLT.SliceCost

/-! # The reciprocal tilt of a power prior

For positive exponent a the tilt decreases it by exactly one.
This describes the entire limiting law, including when 0 < a < 1.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {a : ℝ}

theorem powerMeasure_tilt (a : ℝ) (g : ℝ → ℝ) :
    posteriorMean (powerMeasure a) unitInterval g reciprocalWeight =
      posteriorMean (powerMeasure (a - 1)) unitInterval g 1 := by
  have he : (fun x => absPower a x * (g x * reciprocalWeight x)) =ᵐ[volume.restrict unitInterval]
      fun x => absPower (a - 1) x * g x := by
    filter_upwards [powerMeasure_ae_shift a] with x hx
    rw [← hx]
    ring
  simp only [posteriorMean, powerMeasure_integral, Pi.one_apply, mul_one,
    integral_congr_ae he, integral_congr_ae (powerMeasure_ae_shift a)]

theorem powerMeasure_payoff (ha : -1 < a) :
    priorCost (powerMeasure a) 1 = (a + 1) / (a + 3) := by
  have he := powerMeasure_moment (a := a) (b := 2) (by linarith)
  have hh := powerMeasure_moment (a := a) (b := 0) (by linarith)
  simp only [absPower_sq] at he
  simp only [absPower, Real.rpow_zero, add_zero] at hh
  simp only [priorCost, posteriorMean, Pi.one_apply, mul_one, he, hh, div_div_div_cancel_left₀
    _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem powerMeasure_loss (ha : 0 < a) :
    (∫ x in unitInterval, |x| ∂powerMeasure a) / (inverseMass (powerMeasure a)).toReal =
      a / (a + 2) := by
  rw [← priorCost_reciprocal (powerMeasure_criterion.mpr ha), priorCost, powerMeasure_tilt]
  change priorCost (powerMeasure (a - 1)) 1 = _
  rw [powerMeasure_payoff (by linarith)]
  ring

end Rati.SLT.ProductModel
