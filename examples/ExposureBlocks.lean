/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ExposureBlocks

/-!
# Same absolute pricing errors, opposite outcomes

Take dyadic blocks of correlated claims. A premium of `2⁻ᵏ` throughout block
`k` gives nonsummable absolute errors and still protects against arbitrarily
large daily orders. Reversing its sign on alternating dates preserves every
absolute error but allows exploitation even at one share per day.
-/

namespace Rati.LogicalInduction.Exposure.Examples

open Blocks Carry

private theorem room (i : ℕ) : ∃ k : ℕ, i < 2 ^ (k + 1) :=
  ⟨i, (Nat.lt_succ_self i).trans Nat.lt_two_pow_self⟩

private theorem first (i k : ℕ) (h : 2 ^ k ≤ i) : k ≤ Nat.find (room i) := by
  by_contra! lt
  have hi : i < 2^(Nat.find (room i) + 1) := Nat.find_spec (room i)
  exact hi.not_ge ((Nat.pow_le_pow_right (by decide : 2 > 0) lt).trans h)

/-- Block zero contains dates zero and one. For positive `k`, block `k`
contains precisely dates `2 ^ k` through `2 ^ (k + 1)-1`. -/
noncomputable def dyadic : Blocks where
  id i := Nat.find (room i)
  mono := fun {i j} le => Nat.find_min' (room i) (le.trans_lt (Nat.find_spec (room j)))
  grows k := ⟨2 ^ (k + 1), first _ _ le_rfl⟩

theorem in_block {i k : ℕ} (h : 2 ^ k ≤ i) (u : i < 2 ^ (k + 1)) :
    dyadic.id i = k :=
  (Nat.find_min' (room i) u).antisymm (first i k h)

/-- No price can bound the sum of the absolute exposures on individual trades. -/
theorem no_absolute_bound :
    ¬ ∃ P : Market ℕ ℚ, (book ℚ).Limited dyadic.worlds (Menu.gap dyadic.payoff P) := by
  rw [dyadic.limited_iff]
  rintro ⟨k, hk⟩
  let N := 2 ^ (k + 1) - 1
  have lt : 2 ^ k < (2:ℕ) ^ (k + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  have sub : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ dyadic.current N := by
    intro i hi
    obtain ⟨lo, up⟩ := Finset.mem_Ico.mp hi
    apply Finset.mem_filter.mpr
    unfold N
    exact ⟨Finset.mem_range.mpr (by omega),
      (in_block lo up).trans (in_block (k := k) (by omega) (by omega)).symm⟩
  have bad := (Finset.card_le_card sub).trans (hk N)
  rw [Nat.card_Ico, pow_succ] at bad
  have := Nat.lt_two_pow_self (n := k)
  omega

/-- Premium measured in units of the tradable lot, two shares. -/
noncomputable def bias (i : ℕ) : ℚ := (1/2 : ℚ) ^ dyadic.id i

private theorem positive (i : ℕ) : 0 < bias i := by unfold bias; positivity

private theorem band (i : ℕ) : |bias i| ≤ 1 := by
  rw [abs_of_pos (positive i)]
  exact pow_le_one₀ (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)

/-- Each block contributes one unit to the absolute premium. -/
theorem accumulated (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k), |bias i| = (k : ℚ) + 1 := by
  induction k with
  | zero =>
    have z : dyadic.id 0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (room 0) (by decide))
    simp [bias, z]
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, ih]
    have eq (j : ℕ) (hj : j ∈ Finset.range (2 ^ k)) : |bias (2 ^ k+j)| = (1/2 : ℚ)^k := by
      have lt := Finset.mem_range.mp hj
      rw [abs_of_pos (positive _), bias, in_block (k := k) (by omega) (by
        rw [pow_succ]; omega)]
    rw [Finset.sum_congr rfl eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div_pow]
    push_cast
    field_simp

theorem nonsummable : ¬ ∃ B, ∀ N, (∑ i ∈ Finset.range N, |bias i|) ≤ B := by
  rintro ⟨B, hb⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have h := hb (2 ^ k)
  rw [accumulated] at h
  linarith

/-- The difference between the quotes and the settlement prices violates
the one-sided test. -/
theorem change_unbounded :
    ¬ (book ℚ).Limited dyadic.worlds (Menu.change (quote bias) (center ℚ)) :=
  fun h => nonsummable ((dyadic.change_iff bias).mp h)

private theorem increment (i : ℕ) :
    |step dyadic.carry bias i| ≤ 2 * (bias i - bias (i+1)) := by
  rcases (dyadic.mono (Nat.le_succ i)).eq_or_lt with eq | lt
  · simp [step, carry, eq, bias]
  have half : bias (i+1) ≤ bias i * (1/2) := by
    unfold bias
    rw [← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) lt
  simp [step, carry, lt.ne, abs_of_pos (positive i)]
  linarith

/-- Keeping a constant price within each block is safe even with no order cap. -/
theorem smooth_safe :
    IsLogicalInductorStream dyadic.worlds dyadic.payoff
      (unlimited (lot ℚ)).traders (quote bias) := by
  rw [dyadic.price_iff band (trades_unlimited _)]
  refine ⟨2, fun n => le_trans (Finset.sum_le_sum (fun i _ => increment i)) ?_⟩
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  linarith [positive n, le_abs_self (bias 0), band 0]

noncomputable def alternating (i : ℕ) : ℚ := (-1)^i * bias i

@[simp] theorem same_size (i : ℕ) : |alternating i| = |bias i| := by
  simp [alternating, abs_mul, abs_pow]

example : (∀ n x, 0 ≤ quote bias n x ∧ quote bias n x ≤ 1) ∧
    (∀ n x, 0 ≤ quote alternating n x ∧ quote alternating n x ≤ 1) :=
  ⟨quote_unit band, quote_unit (fun i => by rw [same_size]; exact band i)⟩

private theorem increment_large (i : ℕ) :
    |bias i| ≤ |step dyadic.carry alternating i| := by
  have eq : step dyadic.carry alternating i =
      (-1)^i * (bias i + dyadic.carry i * bias (i+1)) := by
    unfold step alternating
    rw [pow_succ]
    ring
  rw [eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (positive i)]
  have nonneg : 0 ≤ dyadic.carry (R := ℚ) i := by unfold carry; split <;> norm_num
  exact (le_add_of_nonneg_right (mul_nonneg nonneg (positive (i+1)).le)).trans (le_abs_self _)

/-- The alternating quote is exploitable even at one share per date. -/
theorem alternating_unsafe :
    ¬ IsLogicalInductorStream dyadic.worlds dyadic.payoff (book ℚ).full.traders
      (quote alternating) := by
  have h (i : ℕ) : |alternating i| ≤ 1 := (same_size i).le.trans (band i)
  rw [dyadic.price_iff h trades]
  rintro ⟨B, hb⟩
  exact nonsummable ⟨B, fun n =>
    (Finset.sum_le_sum (fun i _ => increment_large i)).trans (hb n)⟩

/-- Both premiums approach zero, so convergence alone does not explain
why alternating signs allow exploitation. -/
theorem both_vanish : ∀ ε : ℚ, 0 < ε →
    ∃ s, ∀ n ≥ s, |bias n| ≤ ε ∧ |alternating n| ≤ ε := by
  have reg := (dyadic.chain.price_iff (trades_unlimited _)
    (dyadic.settles (trades_unlimited _))).mp smooth_safe
  rw [premium_quote] at reg
  intro ε pos
  obtain ⟨s, hs⟩ := reg.2 ε pos
  exact ⟨s, fun n hn => ⟨hs n hn, (same_size n).le.trans (hs n hn)⟩⟩

end Rati.LogicalInduction.Exposure.Examples
