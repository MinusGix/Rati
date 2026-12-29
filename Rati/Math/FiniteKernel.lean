/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A unit vector invisible to a short list of linear tests
-/

public section
namespace Rati.Math

theorem finite_kernel {J K : Type*} [Fintype J] [Fintype K]
    (A : J → K → ℝ) (small : Fintype.card K < Fintype.card J) :
    ∃ v : J → ℝ, ‖v‖ = 1 ∧ ∀ k, ∑ j, v j * A j k = 0 := by
  have hl : ¬ LinearIndependent ℝ A := by
    intro e
    have g := e.fintype_card_le_finrank
    rw [Module.finrank_pi] at g
    exact small.not_ge g
  obtain ⟨w, he, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hl
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hj (congrFun h j)
  refine ⟨‖w‖⁻¹ • w, ?_, fun k => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  have hz : ∑ i, w i * A i k = 0 := by simpa [Finset.sum_apply] using congrFun he k
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hz, mul_zero]

end Rati.Math
