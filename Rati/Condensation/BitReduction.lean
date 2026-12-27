/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitResidue
public import Rati.Condensation.BitLift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The probability ring surviving unbounded inspection orders
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {d b : ℕ} {p q : ℝ}

/-- In the limit all exponents outside multiples of the odd divisor
disappear. The surviving value is an integer polynomial in p^b. -/
theorem reduce_odd (l : 0 < d) (e : p ^ d = 1 / 2) (g : b ∣ d) (o : b.Coprime 2)
    (h : ∀ k : ℕ, ∃ F : ℤ[X], Contact p q (k + 1) F) : Value (p ^ b) q := by
  obtain ⟨P,t⟩ := h 0
  have v := t.value zero_lt_one
  let T (r : ℕ) := if b ∣ r then X ^ (r / b) * (sectionPoly d r P).comp (X ^ (d / b))
    else 0
  refine ⟨∑ r ∈ Finset.range d, T r,?_⟩
  rw [map_sum,← v,eval_sections l]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases a : b ∣ r
  · simp only [T,a, ↓reduceIte,map_mul,map_pow,aeval_X,aeval_comp,
      ← pow_mul, Nat.mul_div_cancel' g, Nat.mul_div_cancel' a]
  simp only [T,a, ↓reduceIte,map_zero,e,residue_zero l e g o v h a,mul_zero]

/-- Half is exactly the dyadic value ring. -/
theorem half_value (v : 0 ≤ q) :
    Value (1 / 2 : ℝ) q ↔ ∃ m n : ℕ, (n : ℝ) = (2 : ℝ) ^ m * q := by
  constructor
  · rintro ⟨H,rfl⟩
    obtain ⟨m,a,b⟩ := half_scale H
    have y : 0 ≤ (a : ℝ) := by rw [← b]; exact mul_nonneg (by positivity) v
    have t : 0 ≤ a := by exact_mod_cast y
    exact ⟨m,a.toNat, by rw [b]; exact_mod_cast Int.toNat_of_nonneg t⟩
  rintro ⟨m,n,u⟩
  refine ⟨C (n : ℤ) * X ^ m,?_⟩
  rw [map_mul,aeval_C,map_natCast,map_pow,aeval_X,u,mul_right_comm,← mul_pow]
  norm_num

end Rati.Condensation.Law.BitPoly
