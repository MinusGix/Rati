/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationWeights

/-!
# Using a distinguished bit to widen the lower bound

Write P = 2^r. Above m = P+1 the equal-bit construction stops excluding
odd parity. We can instead give one bit price Pp and leave the other
bits at p. This shifts the forced block mass to (3P−1)p. For m ≤ 2P
that is at least the required sum of bit prices. Odd parity forces a
strict inequality in the opposite direction.
A mixture on the even block attains these prices with full support.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset
namespace Parity

variable {m r : ℕ}

private def pair (c j : Fin m) : Cube m false :=
  (swap j).symm (swap c (origin m))

/-- One atom at the origin and one on every pair containing c. -/
private def stars (c : Fin m) (x : Cube m false) : ℚ :=
  ∑ j : Fin m, if pair c j = x then 1 else 0

private theorem stars_mass (c : Fin m) :
    (∑ x, stars c x) = (m : ℚ) := by
  unfold stars
  rw [sum_comm]
  simp

private theorem stars_price (c i : Fin m) :
    (∑ x : Cube m false, stars c x * bit (x.val i)) = if c = i then (m : ℚ) - 1 else 1 := by
  have val (j : Fin m) : bit ((pair c j).val i) =
      if c = i then 1 - (if i = j then 1 else 0) else (if i = j then 1 else 0) := by
    change bit (flip j (flip c (origin m).val) i) = _
    by_cases h : c = i
    · subst c
      by_cases e : i = j
      · subst j; simp [flip, origin, bit]
      simp [flip, origin, bit, e]
    by_cases e : i = j
    · subst j; simp [flip, origin, bit, h, Ne.symm h]
    simp [flip, origin, bit, h, Ne.symm h, e]
  simp only [stars, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq, val]
  by_cases h : c = i <;> simp [h, sum_sub_distrib]

/-- Scale up the original full-support solution. Add extra mass to the
origin and to pairs containing c, keeping all other bit prices equal. -/
def shifted (c : Fin m) (r : ℕ) : Rows m r false → ℚ
  | .inl x => ((m : ℚ) - 1 - 2 ^ r) * witness m r (.inl x) +
      (2 ^ r - 1) * (stars c x + if x = origin m then (m : ℚ) - 2 + 2 ^ r - 1 else 0)
  | .inr j => 2 ^ j.val * ((m : ℚ) - 2)

theorem shifted_price (hm : 2 ≤ m) (c i : Fin m) (r : ℕ) :
    price r false (shifted c r) i =
      if c = i then 2 ^ r * ((m : ℚ) - 2) else (m : ℚ) - 2 := by
  have zero (x : Cube m false) :
      (if x = origin m then (m : ℚ) - 2 + 2 ^ r - 1 else 0) * bit (x.val i) = 0 := by
    split
    · next e => subst x; simp [origin, bit]
    · exact zero_mul _
  have p := witness_price hm r i
  unfold price at p
  simp only [price, shifted, add_mul, mul_assoc, zero, add_zero, sum_add_distrib,
    ← mul_sum, p, stars_price]
  split <;> ring

theorem shifted_block (c : Fin m) (r : ℕ) :
    block r false (shifted c r) = (3 * 2 ^ r - 1) * ((m : ℚ) - 2) := by
  have p := witness_block m r
  unfold block at p
  simp only [block, shifted, sum_add_distrib, ← mul_sum, Fintype.sum_ite_eq',
    stars_mass, p]
  ring

theorem shifted_pos (c : Fin m) (large : 2 ^ r + 1 < m)
    (w : Rows m r false) : 0 < shifted c r w := by
  have wide : (2 : ℚ) ^ r + 1 < m := by exact_mod_cast large
  have one : (1 : ℚ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have small : (0 : ℚ) < m - 2 := by linarith
  rcases w with x | j
  · rw [shifted]
    refine add_pos_of_pos_of_nonneg
      (mul_pos (by linarith) (witness_pos m r (.inl x))) ?_
    have sum : 0 ≤ stars c x := sum_nonneg fun _ _ => by split <;> norm_num
    refine mul_nonneg (sub_nonneg.mpr one) (add_nonneg sum ?_)
    split <;> linarith
  rw [shifted]
  positivity

theorem shifted_even (a c : Fin m) (ne : c ≠ a) (large : 2 ^ r + 1 < m) :
    Feasible (survey a r false (some c)) eraseInput := by
  have bits : 2 ≤ m := by omega
  refine ⟨shifted c r, fun w _ => shifted_pos c large w, (forced a false (some c) _).mpr ?_⟩
  simp [shifted_price bits, ne, shifted_block, shifted]
  ring

theorem shifted_odd (a c : Fin m) (many : 3 ≤ m) (width : m ≤ 2 ^ (r + 1)) :
    ¬ Feasible (survey a r true (some c)) eraseInput := by
  rintro ⟨μ, hμ, read⟩
  have pos (x : Cube m true) : 0 < μ (.inl x) := hμ _ (mem_univ _)
  obtain ⟨_, eq, mass⟩ := (forced a true (some c) μ).mp read
  let p := price r true μ a
  have nonneg : 0 ≤ p := by
    apply sum_nonneg
    intro x _
    exact mul_nonneg (pos x).le (by unfold bit; split <;> norm_num)
  have size : block r true μ = (3 * 2 ^ r - 1) * p := by
    simp only [Option.getD_some, eq c, ↓reduceIte] at mass
    unfold p
    linarith
  have value (i : Fin m) :
      price r true μ i = p + if c = i then (2 ^ r - 1) * p else 0 := by
    rw [eq]
    unfold p
    by_cases e : c = i <;> simp only [Option.some.injEq, e, ↓reduceIte] <;> ring
  have sum : (∑ i, price r true μ i) = (m - 1 + 2 ^ r : ℚ) * p := by
    simp only [value, sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have strict : block r true μ < ∑ i, price r true μ i := by
    unfold block price
    rw [sum_comm]
    simp_rw [← mul_sum, count_bits]
    apply sum_lt_sum
    · intro x _
      exact le_mul_of_one_le_right (pos x).le (by exact_mod_cast odd_positive x)
    obtain ⟨x, h⟩ := odd_large many
    exact ⟨x, mem_univ _, lt_mul_of_one_lt_right (pos x) (by exact_mod_cast h)⟩
  rw [size, sum] at strict
  rw [pow_succ] at width
  have cap : (m : ℚ) ≤ 2 ^ r * 2 := by exact_mod_cast width
  exact strict.not_ge (mul_le_mul_of_nonneg_right (by linarith) nonneg)

end Parity
end Rati.Bridge.RestrictedContext.Observation
