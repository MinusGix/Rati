/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitTest
public import Rati.Condensation.PolynomialDamping
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Positive polynomial inverses at admissible biases
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set
variable {Q : ℤ[X]} {p : ℝ}

private theorem unit_square {a : ℤ} (l : IsUnit a) : a ^ 2 = 1 := by
  rcases Int.isUnit_eq_one_or l with h | h <;> rw [h] <;> decide

theorem cross_dvd (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    cross ∣ 1 - Q ^ 2 := by
  have a : X - C 0 ∣ 1 - Q ^ 2 := dvd_iff_isRoot.mpr (by
    rw [IsRoot.def,eval_sub,eval_one,eval_pow,unit_square l,sub_self])
  rw [C_0,sub_zero] at a
  obtain ⟨U,b⟩ := a
  have c : X - C 1 ∣ U := by
    have e := congrArg (eval 1) b
    rw [eval_sub,eval_one,eval_pow,unit_square r,sub_self,eval_mul,eval_X,one_mul] at e
    exact dvd_iff_isRoot.mpr e.symm
  obtain ⟨V,d⟩ := c
  exact ⟨-V, by rw [b,d,cross,C_1]; ring⟩

/-- The endpoint conditions make the probability of a mismatch
invertible at every root. The inverse can be positive everywhere. -/
theorem cross_inverse (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    ∃ V : ℤ[X], (∀ x ∈ Icc (0 : ℝ) 1, 0 < aeval x V) ∧
      ∀ p : ℝ, aeval p Q = 0 → aeval p cross * aeval p V = 1 := by
  obtain ⟨U,b⟩ := cross_dvd l r
  refine ⟨cross * U ^ 2 + Q ^ 2,fun x a => ?_,fun p z => ?_⟩
  · rw [map_add, map_mul, map_pow, map_pow]
    have c := (cross_le a).1
    by_cases h : aeval x Q = 0
    · have v := congrArg (aeval x) b
      rw [map_sub,map_one,map_pow,h,zero_pow (by decide : 2 ≠ 0),sub_zero,map_mul] at v
      have y := (mul_ne_zero_iff.mp (v.symm ▸ one_ne_zero :
        aeval x cross * aeval x U ≠ 0))
      exact add_pos_of_pos_of_nonneg (mul_pos (c.lt_of_ne y.1.symm)
        (sq_pos_of_ne_zero y.2)) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (mul_nonneg c (sq_nonneg _)) (sq_pos_of_ne_zero h)
  have v := congrArg (aeval p) b
  simp only [map_sub,map_one,map_pow,z,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero,map_mul] at v
  simp only [map_add,map_pow,map_mul,z]
  linear_combination -(1 + aeval p cross * aeval p U) * v

end Rati.Condensation.Law.BitPoly
