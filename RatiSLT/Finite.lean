/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Information
import Rati.Learning.Measure
import SLT.Setting

/-!
# Excess loss for finite observations

The parameter can vary continuously even when the observations are finite.
The data law need not belong to the model. Support containment is needed only
at the two parameters being compared, and only on the support of the data.
-/

namespace Rati.SLT

open Rati.Learning SingularLearningTheory

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable {d : ℕ} (q : ProbDist X ℝ) (p : (Fin d → ℝ) → ProbDist X ℝ)
variable {w₀ w : Fin d → ℝ}

/-- A change of reference model subtracts its KL divergence from the data law. -/
theorem excessLoss_eq_klDiv_sub (h₀ : AbsCont q (p w₀)) (h : AbsCont q (p w)) :
    excessLoss q.toPMF.toMeasure (fun v => (p v).prob) w₀ w =
      klDiv q (p w) - klDiv q (p w₀) := by
  rw [excessLoss, ProbDist.integral_toPMF, ProbDist.expect, klDiv, klDiv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : q x = 0
  · simp [hx]
  rw [logDensityRatio, ← mul_sub, Real.log_div hx (h x hx), Real.log_div hx (h₀ x hx),
    Real.log_div (h₀ x hx) (h x hx)]
  ring

/-- In a realizable model, zero excess loss identifies the distribution.
Different parameters may still describe that same distribution. -/
theorem excessLoss_eq_zero_iff (h : AbsCont (p w₀) (p w)) :
    excessLoss (p w₀).toPMF.toMeasure (fun v => (p v).prob) w₀ w = 0 ↔ p w₀ = p w := by
  rw [excessLoss_eq_klDiv_sub _ p (AbsCont.refl _) h,
    (klDiv_eq_zero_iff (AbsCont.refl _)).mpr rfl, sub_zero, klDiv_eq_zero_iff h]

end Rati.SLT
