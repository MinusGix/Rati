/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitRadicalTest
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Compatibility between two reciprocal radicals of one half
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {d : ℕ}

private theorem difference (k : ℕ) :
    (2 : ℤ[X]) ^ k * radical 2 (d * (k + 1)) = C (((2 ^ k - 1 : ℕ)) : ℤ) +
      (radical 2 d) * (∑ i ∈ Finset.range (k + 1), ((2 : ℤ[X]) * X ^ d) ^ i) := by
  have a := geom_sum_mul_neg ((2 : ℤ[X]) * X ^ d) (k + 1)
  have l : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  rw [radical,radical,Nat.cast_sub l,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    map_sub,map_pow,map_one,map_ofNat,mul_comm (1 - 2 * X ^ d),a,mul_pow,pow_mul,
    pow_succ (2 : ℤ[X])]
  ring

/-- Raising the degree by a factor k+1 leaves just the
constant 2^k - 1 to invert. -/
theorem radical_compare (k : ℕ) :
    IsCoprime (radical 2 d) (radical 2 (d * (k + 1))) ↔
      IsCoprime (radical 2 d) (C (((2 ^ k - 1 : ℕ)) : ℤ)) := by
  have y : IsCoprime (radical 2 d) (2 : ℤ[X]) := by
    refine ⟨1,X ^ d,?_⟩
    simp [radical,mul_comm]
  have p := y.pow_right (n := k)
  exact (and_iff_right p).symm.trans (IsCoprime.mul_right_iff.symm.trans
    (by rw [difference,IsCoprime.add_mul_left_right_iff]))

theorem radical_compatible (l : 0 < d) (k : ℕ) :
    IsCoprime (radical 2 d) (radical 2 (d * (k + 2))) ↔ k = 0 := by
  have b : 0 < 2 ^ (k + 1) - 1 := by
    rw [pow_succ]
    have : 0 < 2 ^ k := by positivity
    omega
  rw [radical_compare (k+1),constant_coprime Nat.prime_two l b]
  constructor
  · rintro ⟨j,y⟩
    rw [pow_succ] at y
    cases j with
    | zero =>
      rw [pow_zero] at y
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) (show 2 ^ k = 2 ^ 0 by omega)
    | succ j =>
      rw [pow_succ] at y
      omega
  rintro rfl
  exact ⟨0,by decide⟩

end Rati.Condensation.Law.BitPoly
