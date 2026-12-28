/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Completing the square for a Gaussian mixture of exponential tilts -/

namespace Rati.SLT
open MeasureTheory

theorem gaussian_tilt {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Integrable (fun s => Real.exp (s * x - b * s ^ 2 / 2)) volume ∧
    (∫ s : ℝ, Real.exp (s * x - b * s ^ 2 / 2)) =
      Real.exp (x ^ 2 / (2*b)) * Real.sqrt (Real.pi / (b/2)) := by
  have he (s : ℝ) : Real.exp (s * x - b * s ^ 2 / 2) =
      Real.exp (x ^ 2 / (2*b)) * Real.exp (-(b/2) * (s - x/b) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [he]
  refine ⟨((integrable_exp_neg_mul_sq (half_pos hb)).comp_sub_right (x/b)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun s => Real.exp (-(b/2) * s ^ 2)), integral_gaussian]

end Rati.SLT
