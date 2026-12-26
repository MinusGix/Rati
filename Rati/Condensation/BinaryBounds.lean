/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Chord bounds for binary entropy on the unit interval -/

@[expose] public section
namespace Rati.Condensation

open Real

theorem binary_chord {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1 / 2) :
    2 * p * log 2 ≤ binEntropy p := by
  have c := strictConcave_binEntropy.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (show (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, binEntropy_zero, binEntropy_two_inv] at c
  rwa [show 2 * p * (2:ℝ)⁻¹ = p by ring] at c

end Rati.Condensation
