/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionComparator

/-!
# A learned partition recovers a signal invisible within each original market

Give the learner a choice between parity and a refinement marking which
bit the other market just disclosed. Its local models all start at one
half and learn from isolated observations. On duplicated safe data no
collection of efficient isolated parity experts wins, while the trained
learner achieves linear cumulative gain.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Coding

open Rati.LogicalInduction Forecast Forecast.Routing BitCost Real Finset

def options (i : ℕ) : Router := if i = 0 then parity else reveal

theorem uniform_options : Uniform options := by
  have h : Uniform (fun i => fun w => if i = 0 then parity w else reveal w) :=
    Fast.ite (P := fun z : ℕ × Word => z.1 = 0)
      (Fast.fst.eqNat (Fast.const 0)) (fast_parity.comp Fast.snd) (fast_reveal.comp Fast.snd)
  refine Fast.congr h fun z => ?_
  by_cases e : z.1 = 0 <;> simp [options, e]

def learned := train (fun i => partition (options i))

theorem fast_learned : Fast learned := fast_train (uniform_partition uniform_options)

theorem proper_learned : Proper learned :=
  proper_train (E := fun i => partition (options i)) (fun _ => proper_partition _)

theorem static_table : (fun i => flat (static i [])) = static := by
  funext i w
  by_cases e : i = 2 <;> simp [static, flat, coin, constants, e]

theorem small (x : Forecast.Path) (n : ℕ) :
    (used reveal (past x n)).card ≤ 3 := by
  have cover (j : ℕ) : reveal (past x j) ∈ ({0,1,2} : Finset ℕ) := by
    unfold reveal choice
    split_ifs <;> simp
  exact (bounded_of_cover cover n).trans (by decide)

theorem learn_copy (x : Forecast.Path) (n : ℕ) :
    let w := past (duplicate x) (2*n)
    n * log 2 - 3 * (penalty (2*n) + 1) ≤ earnings (partition reveal) w := by
  let w := past (duplicate x) (2*n)
  have e : capital coin (panel reveal (fun i => flat (static i []))) w = 2^n := by
    rw [static_table, reveal_eq]
    exact doubling x n
  have p : 0 < capital coin (panel reveal (fun i => flat (static i []))) w := by
    rw [e]
    positivity
  have good (i : ℕ) : Proper (flat (static i [])) := fun _ => proper_static i []
  have h := learn_table reveal good p
  have q : earnings (panel reveal (fun i => flat (static i []))) w = n * log 2 := by
    rw [earnings, e]
    push_cast
    rw [log_pow]
  rw [q] at h
  have card : ((used reveal w).card : ℝ) ≤ 3 := by exact_mod_cast small (duplicate x) (2*n)
  have z := cost_le reveal w
  rw [show w.length = 2*n from past_length ..] at z
  have nn : 0 ≤ penalty (2*n) := div_nonneg (log_nonneg (by simp)) (by norm_num)
  change _ ≤ earnings (partition reveal) w
  linarith [mul_le_mul_of_nonneg_right card nn]

theorem trained_copy (x : Forecast.Path) (n : ℕ) :
    let w := past (duplicate x) (2*n)
    0 < capital coin learned w ∧
      n * log 2 - 3 * (penalty (2*n) + 1) - 4 * log 2 ≤ earnings learned w := by
  let w := past (duplicate x) (2*n)
  have h : capital coin (partition reveal) w ≤ 2^4 * capital coin learned w :=
    regret (E := fun i => partition (options i)) (fun _ => proper_partition _) 1 w
  have a := pos_partition reveal w
  have b := pos_of_mul_pos_right (a.trans_le h) (by norm_num)
  have e := log_le_log (Rat.cast_pos.mpr a : (0:ℝ) < _) (Rat.cast_le.mpr h)
  push_cast at e
  rw [log_mul (by positivity) (Rat.cast_pos.mpr b).ne', log_pow] at e
  norm_num at e
  refine ⟨b, ?_⟩
  have l := learn_copy x n
  change _ ≤ earnings (partition reveal) w at l
  change _ ≤ earnings learned w
  unfold earnings at l ⊢
  linarith

theorem wins_copy (x : Forecast.Path) : Wins (capital coin learned) (duplicate x) := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (log (max 1 (M:ℝ)) + 10 + 2 * log 12))
  obtain ⟨pos, lower⟩ := trained_copy x n
  refine ⟨2*n, Rat.cast_lt (K := ℝ) |>.mp ((le_max_right 1 _).trans_lt
    ((log_lt_log_iff (by positivity) (Rat.cast_pos.mpr pos)).mp ?_))⟩
  have a := log_le_sub_one_of_pos (show (0:ℝ) < (2*n + 1) / 12 by positivity)
  rw [log_div (by positivity) (by norm_num)] at a
  unfold earnings penalty at lower
  push_cast at lower
  linarith [two_bounds.2, log_nonneg (show (1:ℝ) ≤ 12 by norm_num),
    mul_le_mul_of_nonneg_left two_bounds.1 (Nat.cast_nonneg n)]

theorem learning_gap :
    ∃ x : Forecast.Path,
      (∀ e : ℕ → Rule, (∀ i, Fast (e i)) → (∀ i, Proper (e i)) →
        ¬ Wins (capital coin (panel parity e)) x) ∧
      ExploitsStream (live x) payoff (fair x) (run (place (invest coin learned)) x) := by
  obtain ⟨y, hy⟩ := exists_safe
  refine ⟨duplicate y, ?_, (trade_forecast proper_learned).mpr (wins_copy y)⟩
  intro e hf good win
  have cover (n : ℕ) : parity (past (duplicate y) n) ∈ ({0,1} : Finset ℕ) := by
    unfold parity
    split <;> simp
  obtain ⟨i, hi, h⟩ := winner cover good win
  have localSafe := (both_extract y (i := i) (by simpa using hi)).iff_safe.mpr hy
  exact localSafe _ (hf i) (good i) h

end Rati.SLT.Disclosure.Coding
