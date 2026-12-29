/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchUpper

/-!
# Learning a binary prediction rule by weighted majority

A finite family may have arbitrary nonnegative rational priors. After each
observation, halve the weight of every expert that was wrong. A mistake by
the majority costs at least a quarter of the current total weight. The
proof compares with every expert on every prefix, with no distributional
assumption on outcomes or independence requirement on the experts.
-/

namespace Rati.LogicalInduction.Branching.Experts

open Odds

variable {ι : Type*} [Fintype ι] {f : ι → Rule Bool} {π : ι → ℚ}
    {j : ι} {x : Path} {d b : ℕ}

/-- Weight before observing bit `n`. -/
def weight (f : ι → Rule Bool) (π : ι → ℚ) (x : Path) (n : ℕ) (j : ι) : ℚ :=
  π j * (1 / 2 : ℚ) ^ errors (f j) x n

def totalWeight (f : ι → Rule Bool) (π : ι → ℚ) : Rule ℚ :=
  fun x n => ∑ j, weight f π x n j

def tally (f : ι → Rule Bool) (π : ι → ℚ) (x : Path) (n : ℕ) (b : Bool) : ℚ :=
  ∑ j, if f j x n = b then weight f π x n j else 0

/-- Compare the two totals, resolving equal votes in favor of true. -/
def vote (f : ι → Rule Bool) (π : ι → ℚ) : Rule Bool :=
  fun x n => decide (tally f π x n false ≤ tally f π x n true)

theorem vote_online (online : ∀ j, Online (f j)) (π : ι → ℚ) : Online (vote f π) := by
  intro x y n same
  have eq (b : Bool) : tally f π x n b = tally f π y n b := by
    apply Finset.sum_congr rfl
    intro j _
    rw [weight, weight, errors_online (online j) x y n same, online j x y n same]
  rw [vote, vote, eq false, eq true]

omit [Fintype ι] in
/-- The update multiplies yesterday's weight by exactly one half on a mistake. -/
theorem update (f : ι → Rule Bool) (π : ι → ℚ) (x : Path) (n : ℕ) (j : ι) :
    weight f π x (n + 1) j =
      if f j x n = x n then weight f π x n j else weight f π x n j / 2 := by
  unfold weight
  rw [errors_succ]
  split <;> simp [pow_succ]
  ring

omit [Fintype ι] in
private theorem nonneg (nn : ∀ j, 0 ≤ π j) (f : ι → Rule Bool) (x : Path) (n : ℕ) (j : ι) :
    0 ≤ weight f π x n j := mul_nonneg (nn j) (by positivity)

private theorem combine (f : ι → Rule Bool) (π : ι → ℚ) (x : Path) (n : ℕ) :
    tally f π x n false + tally f π x n true = totalWeight f π x n := by
  unfold tally totalWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases f j x n <;> simp

private theorem change (f : ι → Rule Bool) (π : ι → ℚ) (x : Path) (n : ℕ) :
    2 * totalWeight f π x (n + 1) = totalWeight f π x n + tally f π x n (x n) := by
  unfold totalWeight tally
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [update]
  split <;> ring

private theorem no_increase (nn : ∀ j, 0 ≤ π j) (f : ι → Rule Bool) (x : Path) (n : ℕ) :
    totalWeight f π x (n + 1) ≤ totalWeight f π x n := by
  apply Finset.sum_le_sum
  intro j _
  rw [update]
  split <;> linarith [nonneg nn f x n j]

/-- On a missed bit, at least half of the weight is halved. -/
theorem shrink {n : ℕ} (miss : vote f π x n ≠ x n) :
    totalWeight f π x (n + 1) ≤ 3 / 4 * totalWeight f π x n := by
  have h := change f π x n
  have eq := combine f π x n
  cases bit : x n <;> simp [vote, bit] at miss h <;> linarith

theorem potential (nn : ∀ j, 0 ≤ π j) (f : ι → Rule Bool) (x : Path) (n : ℕ) :
    totalWeight f π x n ≤ (3 / 4 : ℚ) ^ errors (vote f π) x n * ∑ j, π j := by
  induction n with
  | zero => simp [totalWeight, weight]
  | succ n ih =>
    rw [errors_succ]
    split
    · rw [Nat.add_zero]
      exact (no_increase nn f x n).trans ih
    · rw [pow_succ', mul_assoc]
      exact (shrink ‹_›).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- The exact multiplicative mistake guarantee holds simultaneously for
every comparator and horizon, even if the best expert changes. -/
theorem comparison (nn : ∀ j, 0 ≤ π j) (f : ι → Rule Bool) (x : Path) (n : ℕ) (j : ι) :
    π j * (1 / 2 : ℚ) ^ errors (f j) x n ≤
      (3 / 4 : ℚ) ^ errors (vote f π) x n * ∑ i, π i :=
  (Finset.single_le_sum (fun i _ => nonneg nn f x n i) (Finset.mem_univ j)).trans
    (potential nn f x n)

private theorem count {m l : ℕ} (h : (1 / 2 : ℚ) ^ l ≤ (3 / 4 : ℚ) ^ m) :
    m ≤ 5 * l / 2 := by
  have le : (3 / 4 : ℚ) ^ (5 * l) ≤ (3 / 4 : ℚ) ^ (m * 2) := by
    rw [pow_mul, pow_mul]
    calc
      _ ≤ ((1 / 2 : ℚ) ^ 2) ^ l := pow_le_pow_left₀ (by norm_num) (by norm_num) l
      _ = ((1 / 2 : ℚ) ^ l) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
  have := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp le
  omega

/-- If the expert starts with at least a `2⁻ᵇ` share of the total, each
mistake or bit of prior cost contributes at most five halves to the
learner's mistake count. This uses `(3/4)^5 ≤ (1/2)^2`. -/
theorem mistakes (nn : ∀ i, 0 ≤ π i) (pos : 0 < π j)
    (share : ∑ i, π i ≤ π j * 2 ^ b) (f : ι → Rule Bool) (x : Path) (n : ℕ) :
    errors (vote f π) x n ≤ 5 * (b + errors (f j) x n) / 2 := by
  have live := pos.trans_le (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ j))
  apply count
  apply le_of_mul_le_mul_right _ live
  refine le_trans (mul_le_mul_of_nonneg_left share (by positivity)) ?_
  refine le_trans (le_of_eq ?_) (comparison nn f x n j)
  rw [pow_add, mul_comm (π j) (2 ^ b), mul_mul_mul_comm, ← mul_pow]
  norm_num [mul_comm]

theorem exists_share (pos : 0 < π j) : ∃ b : ℕ, ∑ i, π i ≤ π j * 2 ^ b := by
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt ((∑ i, π i) / π j) (by norm_num : (1 : ℚ) < 2)
  refine ⟨b, ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ pos).mp hb).le

end Rati.LogicalInduction.Branching.Experts
