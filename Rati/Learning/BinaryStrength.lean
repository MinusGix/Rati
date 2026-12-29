/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryRecovery
import Rati.Learning.BinaryLinkExamples

/-!
# Link strength is one of the two endpoint measurements

When the bias ranges from zero to a half, the archive is
governed by the smaller of the survey link strength and the
chance that a reading certifies a true input.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

variable {Θ A : Type*} [Fintype A] (K : Channel Bool A ℝ)
    {U : Channel Θ Bool ℝ} {M N : ℕ → ℕ}

theorem half_strength : fraction K (1 / 2) = BinaryLink.strength K := by
  rw [fraction_half,triangular,Finset.sum_div,BinaryLink.strength_formula]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term_comm,term,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Even if the strength is positive, all information about
rare events may be lost at a linear rate. -/
theorem survey_recovery (h : BiasRange U 0 (1 / 2)) (hn : Tendsto N atTop atTop) :
    Vanishing (K.comp U) U M N ↔
      K false ≠ K true ∧
        if 0 < min (certified K true) (BinaryLink.strength K)
        then AtLeast M N (1 / min (certified K true) (BinaryLink.strength K))
        else Superquadratic M N := by
  have he := h.recovery K hn (M:=M)
  rw [fraction_zero, half_strength] at he
  exact he

end Rati.Learning.SampleConversion.BinarySource
