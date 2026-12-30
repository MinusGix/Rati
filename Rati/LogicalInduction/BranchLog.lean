/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchTarget
import Rati.LogicalInduction.BranchLogBlocks

/-!
# The exact logarithmic preview threshold

With floor log base b of i+1 extra bits at date i, the cost of the kth
complete block is (b−1)(b/4)^k. Over an Archimedean ordered field, the
finite totals are bounded exactly for b below four. At the critical base
the cost of any extra allowance indexed by block reduces to its original
cost on the shorter clock, so the same threshold applies recursively.
-/

namespace Rati.LogicalInduction.Branching.Preview

open Universal Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {b : ℕ}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem log_prefix (hb : 2 ≤ b) (f : ℕ → R) (k : ℕ) :
    (∑ i ∈ range (b ^ k - 1), f (Nat.log b (i + 1))) =
      ((b : R) - 1) * ∑ j ∈ range k, (b : R) ^ j * f j := by
  rw [sum_log_blocks hb, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  ring

/-- Exact reduction to whole blocks. No monotonicity of f is required. -/
theorem log_blocks_iff (hb : 2 ≤ b) {f : ℕ → R} (nn : ∀ j, 0 ≤ f j) :
    FiniteCost (fun i => f (Nat.log b (i + 1))) ↔ FiniteCost (fun j => (b : R) ^ j * f j) := by
  have pos : 0 < (b : R) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < b from hb))
  constructor
  · rintro ⟨_, B, cap⟩
    refine ⟨fun j => mul_nonneg (by positivity) (nn j), B / (b - 1 : R), fun k => ?_⟩
    rw [le_div_iff₀' pos, ← log_prefix hb]
    exact cap _
  rintro ⟨_, B, cap⟩
  refine ⟨fun _ => nn _, ((b : R) - 1) * B, fun n => ?_⟩
  have le : n ≤ b ^ n - 1 := by have := Nat.lt_pow_self (n := n) hb; omega
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => nn _)) ?_
  rw [log_prefix hb]
  exact mul_le_mul_of_nonneg_left (cap n) pos.le

private theorem geometric_iff [Archimedean R] {r : R} (nn : 0 ≤ r) :
    FiniteCost (fun k => r ^ k) ↔ r < 1 := by
  constructor
  · rintro ⟨_, B, cap⟩
    by_contra! ge
    obtain ⟨n, large⟩ := exists_nat_gt B
    have le : (n : R) ≤ ∑ k ∈ range n, r ^ k := by
      simpa using sum_le_sum (s := range n) fun k _ => one_le_pow₀ ge (n := k)
    exact large.not_ge (le.trans (cap n))
  intro lt
  refine ⟨pow_nonneg nn, 1 / (1 - r), fun n => ?_⟩
  rw [le_div_iff₀ (sub_pos.mpr lt), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg nn n)

variable (R)

/-- At base four, any allowance beyond the critical preview has exactly
the same boundedness test on the sequence of logarithmic blocks. -/
theorem critical_extra_cost_iff (extra : ℕ → ℕ) :
    FiniteCost (fun i => (1 / 4 : R) ^ (Nat.log 4 (i + 1) + extra (Nat.log 4 (i + 1)))) ↔
      FiniteCost (fun j => (1 / 4 : R) ^ extra j) := by
  rw [log_blocks_iff (by decide : 2 ≤ 4) (f := fun j => (1 / 4 : R) ^ (j + extra j))
    (fun _ => by positivity)]
  simp_rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

variable [Archimedean R]

theorem scaled_log_cost_iff (hb : 2 ≤ b) (d : ℕ) :
    FiniteCost (fun i => (1 / 4 : R) ^ (d * Nat.log b (i + 1))) ↔ b < 4 ^ d := by
  rw [log_blocks_iff hb (f := fun j => (1 / 4 : R) ^ (d * j)) (fun _ => by positivity)]
  simp_rw [pow_mul, ← mul_pow]
  rw [geometric_iff (by positivity), div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_lt_one (by positivity)]
  norm_cast

theorem log_cost_iff (hb : 2 ≤ b) :
    FiniteCost (fun i => (1 / 4 : R) ^ Nat.log b (i + 1)) ↔ b < 4 := by
  simpa using scaled_log_cost_iff R hb 1

/-- A logarithmic correction at the critical base needs the same strict
inequality. Base four again incurs unbounded cost. -/
theorem log_log_cost_iff (hb : 2 ≤ b) :
    FiniteCost (fun i => (1 / 4 : R) ^ (Nat.log 4 (i + 1) + Nat.log b (Nat.log 4 (i + 1) + 1))) ↔
      b < 4 :=
  (critical_extra_cost_iff R (fun j => Nat.log b (j + 1))).trans (log_cost_iff R hb)

end Rati.LogicalInduction.Branching.Preview
