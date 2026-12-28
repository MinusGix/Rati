/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Summing polynomially weighted errors
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

theorem summable_sqrt_exp (k : ℕ) :
    Summable fun n : ℕ => (n : ℝ)^k * Real.exp (-Real.sqrt n) := by
  have hs := Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)
  let c : ℝ := (2 * (k + 2)).factorial
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left c) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < c := by unfold c; positivity
  have h := Real.pow_div_factorial_le_exp _ (Real.sqrt_nonneg n) (2 * (k + 2))
  rw [pow_mul, Real.sq_sqrt hn'.le, pow_add] at h
  rw [Real.norm_of_nonneg (by positivity),Real.exp_neg,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [mul_comm c]
  exact (div_le_iff₀ hc).mp h

end Rati.Learning.Classification
