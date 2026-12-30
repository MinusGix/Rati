/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastRecord

/-!
# An exact failure of isolation

Every other bit is copied. Each isolated observer sees a complete
safe stream. A shared observer doubles its capital on every pair.
This is a failure of composition even with two recurrent concepts.
-/

namespace Rati.LogicalInduction.Forecast.Routing

open BitCost

def duplicate (x : Path) : Path := fun n => x (n / 2)

def parity (w : Word) : ℕ := if (0 : ℚ) ≤ (-1)^w.length then 0 else 1

def last (w : Word) : Bool := read w w.tail.length

def copy (w : Word) : ℚ := bit (last w)

private theorem fast_sign {f : Rule} (h : Fast f) :
    Fast (fun w => if 0 ≤ f w then (0 : ℕ) else 1) :=
  Fast.ite (P := fun w => (0 : ℚ) ≤ f w)
    ((Fast.const (0 : ℚ)).le h) (Fast.const 0) (Fast.const 1)

theorem fast_parity : Fast parity := fast_sign (fast_power (-1))

theorem fast_last : Fast last := fast_read.comp (Fast.id.pair Fast.id.tail.length)

theorem fast_copy : Fast copy := fast_bit.comp fast_last

theorem proper_copy : Proper copy := fun w => by
  unfold copy
  cases last w <;> simp [bit]

variable (x : Path) (n : ℕ)

@[simp] theorem parity_even : parity (past x (2*n)) = 0 := by
  norm_num [parity, pow_mul]

@[simp] theorem parity_odd : parity (past x (2*n+1)) = 1 := by
  norm_num [parity, pow_succ, pow_mul]

@[simp] theorem duplicate_even : duplicate x (2*n) = x n := by
  unfold duplicate
  congr 1
  omega

@[simp] theorem duplicate_odd : duplicate x (2*n+1) = x n := by
  unfold duplicate
  congr 1
  omega

theorem pair_record {i : ℕ} (hi : i = 0 ∨ i = 1) :
    record parity i (past (duplicate x) (2*n)) = past x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, past_succ, record_snoc, parity_odd, duplicate_odd,
      past_succ, record_snoc, parity_even, duplicate_even, ih, past_succ]
    rcases hi with rfl | rfl <;> simp

theorem both_extract {i : ℕ} (hi : i = 0 ∨ i = 1) : Extracts parity i (duplicate x) x := by
  apply Set.Subset.antisymm
  all_goals rw [Set.range_subset_iff]
  · intro n
    rcases (show ∃ j, n = 2*j ∨ n = 2*j+1 by exact ⟨n/2, by omega⟩) with ⟨j, rfl | rfl⟩
    · exact ⟨j, (pair_record x j hi).symm⟩
    · change ∃ k, past x k = record parity i (past (duplicate x) (2*j+1))
      rw [past_succ, record_snoc, pair_record x j hi, parity_even, duplicate_even]
      rcases hi with rfl | rfl
      · exact ⟨j+1, by simp [past_succ]⟩
      · exact ⟨j, by simp⟩
  · intro n
    exact ⟨2*n, pair_record x n hi⟩

theorem doubling : capital coin (focus parity 1 copy) (past (duplicate x) (2*n)) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : parity (past (duplicate x) (2*n)) ≠ 1 := by simp
    have c : copy (past (duplicate x) (2*n+1)) = bit (x n) := by
      unfold copy last
      rw [List.length_tail, past_length, Nat.add_sub_cancel, read_past _ (by omega),
        duplicate_even]
    rw [show 2*(n+1)=2*n+1+1 by omega, past_succ, active (parity_odd _ _), c,
      duplicate_odd, past_succ, idle h, ih, pow_succ]
    cases x n <;> norm_num [mass, bit, coin]

theorem copy_wins : Wins (capital coin (focus parity 1 copy)) (duplicate x) := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨2*n, ?_⟩
  rw [doubling]
  exact hn.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)))

theorem isolation_gap :
    ∃ x y : Path, Safe y ∧ (∀ i : ℕ, i = 0 ∨ i = 1 →
      Extracts parity i x y ∧ Isolated parity i x) ∧ ¬ Shared parity 1 x ∧ ¬ Safe x := by
  obtain ⟨y, hy⟩ := exists_safe
  have attack : ¬ Shared parity 1 (duplicate y) := fun sh =>
    sh copy fast_copy proper_copy (copy_wins y)
  exact ⟨duplicate y, y, hy, fun _ hi =>
    ⟨both_extract y hi, (both_extract y hi).iff_safe.mpr hy⟩, attack,
    fun hx => attack (shared_of_safe fast_parity hx 1)⟩

end Rati.LogicalInduction.Forecast.Routing
