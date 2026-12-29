/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Ring

/-!
# Hoeffding's moment bound with a real exponent
-/

public section
namespace Rati.Math
open Real MeasureTheory ProbabilityTheory Set

/-- The centered exponential moment of a reward in the unit interval. -/
theorem unit_moment {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hm : AEMeasurable f μ)
    (h : ∀ᵐ e ∂μ, f e ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (∫ e, exp (t * (f e - ∫ x, f x ∂μ)) ∂μ) ≤ exp (t ^ 2 / 8) := by
  have b := (hasSubgaussianMGF_of_mem_Icc hm h).mgf_le t
  rw [mgf] at b
  convert b using 2
  norm_num
  ring

end Rati.Math
