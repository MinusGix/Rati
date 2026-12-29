/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationPanels

/-!
# Feasibility on parity tables

The extra-row equations force their weights to double successively,
starting with the price p of a reference bit. With r extra rows, the
comparison of an event with its complement fixes the mass of the parity
block. When no bit is distinguished this mass is (2^r + 1)p.
Odd parity makes that impossible for r positive and 2 ≤ m ≤ 2^r + 1.
An explicit weighting of all even assignments is feasible.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset
namespace Parity

variable {m r : ℕ}

private theorem series (p : ℚ) (n : ℕ) :
    (∑ j ∈ range n, (2 : ℚ) ^ j * p) = (2 ^ n - 1) * p := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

private theorem through (p : ℚ) (j : Fin r) :
    (∑ k : Fin r with k < j, (2 : ℚ) ^ k.val * p) = (2 ^ j.val - 1) * p := by
  rw [← series]
  refine sum_bij (fun k _ => k.val) (fun _ h => mem_range.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ e => Fin.ext e) ?_ (fun _ _ => rfl)
  intro n hn
  have lt := mem_range.mp hn
  exact ⟨⟨n, lt.trans j.isLt⟩, mem_filter.mpr ⟨mem_univ _, lt⟩, rfl⟩

private theorem successive (f : Fin r → ℚ) (p : ℚ) :
    (∀ j, f j = p + ∑ k : Fin r with k < j, f k) ↔
    ∀ j, f j = 2 ^ j.val * p := by
  constructor
  · intro eq
    have solve (n : ℕ) (j : Fin r) (hj : j.val = n) : f j = 2 ^ j.val * p := by
      induction n using Nat.strong_induction_on generalizing j with
      | ind n ih =>
        have prefixSum : (∑ k : Fin r with k < j, f k) = (2 ^ j.val - 1) * p := by
          rw [← through p j]
          refine sum_congr rfl fun k hk => ih k.val ?_ k rfl
          rw [← hj]
          exact (mem_filter.mp hk).2
        rw [eq j, prefixSum]
        ring
    exact fun j => solve _ j rfl
  intro h j
  simp only [h, through]
  ring

/-- The small set of extra rows pins down the total mass of the main block. -/
theorem forced (a : Fin m) (b : Bool) (high : Option (Fin m)) (μ : Rows m r b → ℚ) :
    Reads eraseInput (total (survey a r b high) μ) ↔
      (∀ j : Fin r, μ (.inr j) = 2 ^ j.val * price r b μ a) ∧
      (∀ i, price r b μ i =
        if high = some i then 2 ^ r * price r b μ a else price r b μ a) ∧
      block r b μ = 2 * price r b μ (high.getD a) + (2 ^ r - 1) * price r b μ a := by
  rw [equations, successive (fun j => μ (.inr j)), and_left_comm]
  apply and_congr_right
  intro h
  have powers : (∑ j, μ (.inr j)) = (2 ^ r - 1) * price r b μ a := by
    simp only [h]
    rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℚ) ^ i * price r b μ a), series]
  rw [powers]
  apply and_congr
  · refine forall_congr' fun i => ?_
    by_cases e : high = some i
    · simp only [e, ↓reduceIte]
      constructor <;> intro eq <;> linarith
    simp only [e, ↓reduceIte, add_zero]
  constructor <;> intro eq <;> linarith

/-- Keep a uniform positive contribution on every even assignment, with
extra mass on the all-zero assignment. Give the extra rows powers of two. -/
def witness (m r : ℕ) : Rows m r false → ℚ
  | .inl x => 2 / Fintype.card (Cube m false) + if x = origin m then 2 ^ r - 1 else 0
  | .inr j => 2 ^ j.val

private theorem positive (m : ℕ) : 0 < (Fintype.card (Cube m false) : ℚ) := by
  have : Nonempty (Cube m false) := ⟨origin m⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem witness_price (hm : 2 ≤ m) (r : ℕ) (i : Fin m) :
    price r false (witness m r) i = 1 := by
  have zero (x : Cube m false) :
      (if x = origin m then (2 : ℚ) ^ r - 1 else 0) * bit (x.val i) = 0 := by
    split
    · next e => subst x; simp [origin, bit]
    · exact zero_mul _
  simp only [price, witness, add_mul, zero, add_zero, ← mul_sum, mass_half hm]
  have pos := positive m
  field_simp

theorem witness_block (m r : ℕ) : block r false (witness m r) = 2 ^ r + 1 := by
  simp only [block, witness, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (positive m).ne', Fintype.sum_ite_eq']
  ring

theorem witness_pos (m r : ℕ) (w : Rows m r false) : 0 < witness m r w := by
  rcases w with x | j
  · rw [witness]
    refine add_pos_of_pos_of_nonneg (div_pos (by norm_num) (positive m)) ?_
    split
    · exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    · exact le_rfl
  rw [witness]
  positivity

theorem even_works (hm : 2 ≤ m) (a : Fin m) (r : ℕ) :
    Feasible (survey a r false none) eraseInput := by
  refine ⟨witness m r, fun w _ => witness_pos m r w, (forced a false none _).mpr ?_⟩
  simp [witness_price hm, witness_block, witness]
  ring

theorem odd_fails (extra : 0 < r) (a : Fin m) (width : m ≤ 2 ^ r + 1) :
    ¬ Feasible (survey a r true none) eraseInput := by
  rintro ⟨μ, hμ, read⟩
  have pos (x : Cube m true) : 0 < μ (.inl x) := hμ _ (mem_univ _)
  obtain ⟨_, raw, mass⟩ := (forced a true none μ).mp read
  have eq : ∀ i, price r true μ i = price r true μ a := by simpa using raw
  have size : block r true μ = (2 ^ r + 1) * price r true μ a := by
    change block r true μ = 2 * price r true μ a + (2 ^ r - 1) * price r true μ a at mass
    linarith
  have p : 0 < price r true μ a := by
    have live : 0 < block r true μ :=
      sum_pos (fun x _ => pos x) ⟨swap a (origin m), mem_univ _⟩
    rw [size] at live
    exact pos_of_mul_pos_right live (by positivity)
  have value : (∑ x : Cube m true, μ (.inl x) * (ones x.val).card) =
      m * price r true μ a := by
    calc
      _ = ∑ i, price r true μ i := by
        unfold price
        rw [sum_comm]
        simp_rw [← mul_sum, count_bits]
      _ = _ := by simp only [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have each (x : Cube m true) (_ : x ∈ univ) :
      μ (.inl x) ≤ μ (.inl x) * (ones x.val).card :=
    le_mul_of_one_le_right (pos x).le (by exact_mod_cast odd_positive x)
  have le : block r true μ ≤ m * price r true μ a := (sum_le_sum each).trans_eq value
  rw [size] at le
  have n : 2 ^ r + 1 ≤ m := by exact_mod_cast le_of_mul_le_mul_right le p
  have many : 3 ≤ m := by
    have : 1 < (2 : ℕ) ^ r := one_lt_pow₀ (by decide) extra.ne'
    omega
  obtain ⟨x, h⟩ := odd_large many
  have strict : block r true μ < m * price r true μ a :=
    (sum_lt_sum each ⟨x, mem_univ _, lt_mul_of_one_lt_right (pos x)
      (by exact_mod_cast h)⟩).trans_eq value
  rw [size] at strict
  exact strict.not_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast width) p.le)

end Parity
end Rati.Bridge.RestrictedContext.Observation
