/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastNewLabels

/-!
# When testing each concept suffices

For an efficient schedule depending just on the date, checking every
submarket with shared observations characterizes global safety on
every path exactly for schedules with finite range. Recurrence of each
individual concept does not remove the obstruction.
-/

namespace Rati.LogicalInduction.Forecast.Routing

open BitCost

variable {l : ℕ → ℕ}

theorem more_labels (h : (Set.range l).Infinite) (n : ℕ) :
    ∃ m, n ≤ m ∧ fresh l m = true := by
  obtain ⟨i, hi, old⟩ := h.exists_notMem_finset ((Finset.range n).image l)
  change ∃ m, l m = i at hi
  refine ⟨Nat.find hi, ?_, (first_iff l _).mpr ?_⟩
  · exact le_of_not_gt fun lt => old (Finset.mem_image.mpr
      ⟨_, Finset.mem_range.mpr lt, Nat.find_spec hi⟩)
  · rw [Nat.find_spec hi]
    exact fun _ hj => Nat.find_min hi hj

def enter (l : ℕ → ℕ) : Rule := fun w => if fresh l w.length then 1 else coin w

theorem fast_enter (hl : Fast (dated l)) : Fast (enter l) :=
  (fast_fresh hl).choose (Fast.const 1) fast_coin

theorem proper_enter (l : ℕ → ℕ) : Proper (enter l) := by
  intro w
  unfold enter
  split <;> norm_num [coin]

theorem enter_step (l : ℕ → ℕ) (x : Path) (n : ℕ) :
    capital coin (enter l) (past (overwrite l x) (n+1)) =
      capital coin (enter l) (past (overwrite l x) n) * (if fresh l n then 2 else 1) := by
  rw [past_succ, capital_snoc]
  congr 1
  by_cases h : fresh l n
  · norm_num [enter, overwrite, coin, mass, h]
  · rw [show enter l (past (overwrite l x) n) = coin (past (overwrite l x) n) by
        simp [enter, h], div_self (mass_pos coin_interior _ _).ne', ite_eq_right h]

theorem enter_wins (inf : (Set.range l).Infinite) (x : Path) :
    Wins (capital coin (enter l)) (overwrite l x) := by
  let d (n : ℕ) := capital coin (enter l) (past (overwrite l x) n)
  have mono : Monotone d := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [d]
    rw [enter_step]
    exact le_mul_of_one_le_right (capital_nonneg coin_interior (proper_enter l) _)
      (by split <;> norm_num)
  have high (k : ℕ) : ∃ n, 2^k ≤ d n := by
    induction k with
    | zero => exact ⟨0, by simp [d]⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, e⟩ := more_labels inf n
      refine ⟨m+1, ?_⟩
      dsimp [d]
      rw [enter_step, ite_eq_left e, pow_succ]
      exact mul_le_mul_of_nonneg_right (hn.trans (mono hm)) (by norm_num)
  intro M
  obtain ⟨k, hk⟩ := exists_nat_gt M
  obtain ⟨n, hn⟩ := high k
  exact ⟨n, (hk.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)) : (k:ℚ) < 2^k)).trans_le hn⟩

theorem local_failure (hl : Fast (dated l)) (inf : (Set.range l).Infinite) :
    ∃ x, (∀ i, Shared (dated l) i x) ∧ ¬ Safe x := by
  obtain ⟨y, hy⟩ := exists_safe
  exact ⟨overwrite l y, overwrite_shared hl hy, fun safe =>
    safe_iff_prediction.mp safe _ (fast_enter hl) (proper_enter l) (enter_wins inf y)⟩

theorem schedule_iff (hl : Fast (dated l)) :
    (∀ x, (∀ i, Shared (dated l) i x) → Safe x) ↔ (Set.range l).Finite := by
  constructor
  · intro universal
    by_contra inf
    obtain ⟨x, localSafe, attack⟩ := local_failure hl inf
    exact attack (universal x localSafe)
  · intro fin x h
    have cover (n : ℕ) : dated l (past x n) ∈ fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact Set.mem_range_self _
    exact (finite_iff hl cover).mpr fun i _ => h i

/-- Every label occurs arbitrarily late and the implication still fails. -/
theorem recurrent_gap :
    ∃ s : Router, Fast s ∧ (∀ i n : ℕ, ∃ m ≥ n, ∀ x, s (past x m) = i) ∧
      ∃ x, (∀ i, Shared s i x) ∧ ¬ Safe x := by
  let l := fun n : ℕ => n.unpair.1
  have hl : Fast (dated l) := Fast.fst.comp Fast.id.length.unpair
  have surj : Function.Surjective l := fun i => ⟨Nat.pair i 0, by simp [l]⟩
  have inf : (Set.range l).Infinite := by
    rw [Set.range_eq_univ.mpr surj]
    exact Set.infinite_univ
  refine ⟨_, hl, ?_, local_failure hl inf⟩
  exact fun i n => ⟨Nat.pair i n, Nat.right_le_pair .., fun x => by simp [dated, l]⟩

end Rati.LogicalInduction.Forecast.Routing
