/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchWindows

/-!
# Divergent total gap with bounded separated sums

In block k the gap is one third of 4^(-2^k) and the block lasts 4^(2^k)
days. Every block contributes one third in total. A separated set can use
at most one day per 2^k consecutive days in that block, so its contribution
is at most one third of 2^(-k). This gives a common bound of two thirds
for every such set, even though every day is strictly below critical error.
-/

namespace Rati.LogicalInduction.Branching.Display

open Finset

namespace Sparse

/-- Number of days in the k-th block. -/
def length (k : ℕ) : ℕ := 4 ^ (2 ^ k : ℕ)

/-- First day of the k-th block. -/
def start : ℕ → ℕ
  | 0 => 0
  | k + 1 => start k + length k

theorem increasing : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [start]
  exact Nat.lt_add_of_pos_right (by unfold length; positivity)

private theorem cover (i : ℕ) : ∃ k, i < start (k + 1) :=
  ⟨i, (Nat.lt_succ_self i).trans_le (increasing.id_le _)⟩

/-- Index of the unique block containing day i. -/
def block (i : ℕ) : ℕ := Nat.find (cover i)

theorem block_offset {k i : ℕ} (hi : i < length k) : block (start k + i) = k := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨by rw [start]; omega, fun j hj => ?_⟩
  exact not_lt.mpr ((increasing.monotone hj).trans (Nat.le_add_right _ _))

def rate (k : ℕ) : ℚ := (1 / 3) * (1 / 4 : ℚ) ^ (2 ^ k : ℕ)

/-- Public error tolerance as a fraction of the current radius. -/
def δ (i : ℕ) : ℚ := 2 / 3 - rate (block i)

theorem rate_pos (k : ℕ) : 0 < rate k := by
  unfold rate
  positivity

theorem bounds (i : ℕ) : 0 ≤ δ i ∧ δ i < 2 / 3 := by
  have low : rate (block i) ≤ 1 / 3 :=
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  exact ⟨sub_nonneg.mpr (low.trans (by norm_num)), sub_lt_self _ (rate_pos _)⟩

theorem day {k i : ℕ} (hi : i < length k) : gap δ (start k + i) = rate k := by
  rw [gap, δ, block_offset hi, sub_sub_cancel, max_eq_right (rate_pos k).le]

private theorem volume (k : ℕ) : (length k : ℚ) * rate k = 1 / 3 := by
  rw [length, Nat.cast_pow, rate, mul_left_comm, ← mul_pow]
  norm_num

/-- The public tolerances can increase monotonically. -/
theorem monotone : Monotone δ := by
  intro i j le
  have e : block i ≤ block j :=
    Nat.find_min' (cover i) (le.trans_lt (Nat.find_spec (cover j)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right (by decide) e))
    (by norm_num)) _

/-- Every fixed subcritical threshold is eventually exceeded. -/
theorem approaches {b : ℚ} (below : b < 2 / 3) : ∃ n, ∀ i ≥ n, b < δ i := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 / 3) / (2 / 3 - b))
  have big : (k : ℚ) < length k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).trans
      (Nat.lt_pow_self (by decide : 1 < (4 : ℕ)))
  have small : rate k < 2 / 3 - b := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℚ) ≤ length k)
    rw [volume]
    exact (div_lt_iff₀ (sub_pos.mpr below)).mp (hk.trans big)
  refine ⟨start k, fun i hi => lt_of_lt_of_le ?_ (monotone hi)⟩
  have first : block (start k) = k := block_offset (by unfold length; positivity : 0 < length k)
  rw [δ, first]
  linarith

/-- The sum over all days grows by one third in every block. -/
theorem raw (k : ℕ) : mass Set.univ (gap δ) (start k) = (k : ℚ) / 3 := by
  induction k with
  | zero => simp [mass, start]
  | succ k ih =>
    have step : (∑ i ∈ range (length k), gap δ (start k + i)) = 1 / 3 := by
      trans ∑ _ ∈ range (length k), rate k
      · exact sum_congr rfl (fun i hi => day (mem_range.mp hi))
      rw [sum_const, card_range, nsmul_eq_mul, volume]
    simp only [mass, Set.indicator_univ] at ih ⊢
    rw [start, sum_range_add, ih, step, Nat.cast_succ]
    ring

theorem divergent : ¬ Costed Set.univ (gap δ) := by
  rintro ⟨B, bound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * B)
  have small := bound (start k)
  rw [raw] at small
  linarith

/-- Divide a block of q·u days into q chunks. The quotient by u is
injective on dates separated by at least u days. -/
private theorem chunks {q u : ℕ} (A : Finset ℕ) (pos : 0 < u)
    (inside : ∀ i ∈ A, i < q * u)
    (spaced : ∀ i ∈ A, ∀ j ∈ A, i < j → u ≤ j - i) : A.card ≤ q := by
  have ordered {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i / u ≠ j / u := by
    intro eq
    have less := Nat.lt_mul_div_succ j pos
    rw [← eq, mul_add, mul_one, mul_comm u] at less
    have le := Nat.div_mul_le_self i u
    have long := spaced i hi j hj lt
    omega
  rw [← card_range q]
  apply card_le_card_of_injOn (fun i => i / u)
  · exact fun i hi => mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (inside i hi))
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt (fun lt => ordered hj hi lt eq.symm))
    (le_of_not_gt (fun lt => ordered hi hj lt eq))

private def count (k : ℕ) : ℕ := 2 ^ (2 * 2 ^ k - k)

private theorem factor (k : ℕ) : length k = count k * 2 ^ k := by
  have le : k ≤ 2 * 2 ^ k := by have := Nat.lt_two_pow_self (n := k); omega
  rw [count, ← pow_add, Nat.sub_add_cancel le, pow_mul]
  rfl

private theorem scaled (k : ℕ) :
    (count k : ℚ) * rate k = (1 / 3) * (1 / 2 : ℚ) ^ k := by
  have h := volume k
  rw [factor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm _ ((2 : ℚ) ^ k),
    mul_assoc] at h
  apply mul_left_cancel₀ (by positivity : (2 : ℚ) ^ k ≠ 0)
  rw [h, mul_left_comm, ← mul_pow]
  norm_num

variable {s : Set ℕ}

/-- In block k, two selected dates must differ by more than 2^k. -/
theorem spacing (hs : Separated δ s) {i j k : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (lt : i < j) (g : gap δ i = rate k) : 2 ^ k < j - i := by
  have strict := hs i hi j hj lt
  rw [g, rate] at strict
  exact lt_of_not_ge fun le => strict.not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) le)
      (by norm_num))

/-- A block contributes only a geometric amount to any separated sum. -/
theorem block_bound (hs : Separated δ s) (k : ℕ) :
    (∑ i ∈ range (length k), s.indicator (gap δ) (start k + i)) ≤
      (1 / 3) * (1 / 2 : ℚ) ^ k := by
  classical
  let A := (range (length k)).filter fun i => start k + i ∈ s
  have cap : A.card ≤ count k := by
    apply chunks (u := 2 ^ k) A (by positivity)
    · intro i hi
      rw [← factor]
      exact mem_range.mp (mem_filter.mp hi).1
    intro i hi j hj lt
    have far := spacing hs (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (Nat.add_lt_add_left lt _) (day (mem_range.mp (mem_filter.mp hi).1))
    omega
  calc
    _ = ∑ i ∈ A, gap δ (start k + i) := by simp [A, sum_filter, Set.indicator]
    _ = ∑ _ ∈ A, rate k := sum_congr rfl fun _ hi => day (mem_range.mp (mem_filter.mp hi).1)
    _ = (A.card : ℚ) * rate k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (count k : ℚ) * rate k :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (rate_pos k).le
    _ = _ := scaled k

private theorem at_start (hs : Separated δ s) (k : ℕ) :
    mass s (gap δ) (start k) ≤ (2 / 3) * (1 - (1 / 2 : ℚ) ^ k) := by
  induction k with
  | zero => simp [mass, start]
  | succ k ih =>
    unfold mass at ih ⊢
    rw [start, sum_range_add, pow_succ]
    refine (add_le_add ih (block_bound hs k)).trans_eq ?_
    ring

/-- One explicit bound works for every horizon and every separated set. -/
theorem uniform (hs : Separated δ s) (n : ℕ) : mass s (gap δ) n ≤ 2 / 3 := by
  have le : mass s (gap δ) n ≤ mass s (gap δ) (start n) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (increasing.id_le n))
      (fun i _ _ => Set.indicator_nonneg (fun j _ => gap_nonneg δ j) i)
  exact le.trans ((at_start hs n).trans (mul_le_of_le_one_right (by norm_num)
    (sub_le_self _ (by positivity))))

theorem finite : FiniteGaps δ := fun _ hs => ⟨2 / 3, uniform hs⟩

end Sparse

/-- Bounded totals on separated dates are strictly weaker than bounded
total gap, even when the display is strictly subcritical every day. -/
theorem sparse_example :
    ∃ δ : ℕ → ℚ, (∀ i, 0 ≤ δ i ∧ δ i < 2 / 3) ∧
      ¬ Costed Set.univ (gap δ) ∧ FiniteGaps δ :=
  ⟨Sparse.δ, Sparse.bounds, Sparse.divergent, Sparse.finite⟩

end Rati.LogicalInduction.Branching.Display
