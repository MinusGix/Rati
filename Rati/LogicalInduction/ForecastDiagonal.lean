/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastGrowth

/-!
# A single path defeating countably many rivals

On day k admit k+1 new martingales. Credit their entire past history
at today's prices and give each weight 8⁻ᵏ. The total cost of new
accounts is at most 2⁻ᵏ. Always take the cheaper child of the aggregate.

One index will name a program and the other a candidate loss bound.
The construction needs only a finite triangle of evaluations each day.
-/

namespace Rati.LogicalInduction.Forecast

abbrev ArrayRule := ℕ → ℕ → Rule

structure Valid (d : ArrayRule) : Prop where
  fair : ∀ k e, Martingale coin (d k e)
  initial : ∀ k e, d k e [] = 1

def cohort (d : ArrayRule) (k : ℕ) (w : Word) : ℚ :=
  ∑ e ∈ Finset.range (k+1), d k e w / 8^k

def pool (d : ArrayRule) (n : ℕ) (w : Word) : ℚ := ∑ k ∈ Finset.range n, cohort d k w

def total (d : ArrayRule) (w : Word) : ℚ := pool d w.length w

def cheaper (d : ArrayRule) (w : Word) : Bool :=
  decide (total d (w ++ [true]) ≤ total d (w ++ [false]))

def trace (g : Word → Bool) : ℕ → Word
  | 0 => []
  | n+1 => trace g n ++ [g (trace g n)]

def follow (g : Word → Bool) : Path := fun n => g (trace g n)

theorem past_follow (g : Word → Bool) (n : ℕ) : past (follow g) n = trace g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [past_succ, ih]; rfl

theorem follow_step (g : Word → Bool) (n : ℕ) :
    g (past (follow g) n) = follow g n := by rw [past_follow]; rfl

variable {d : ArrayRule}

theorem Martingale.double {f : Rule} (h : Martingale coin f) (w : Word) :
    f (w ++ [true]) + f (w ++ [false]) = 2 * f w := by
  have a := h.fair w
  unfold coin at a
  linarith

theorem Martingale.max_capital {f : Rule} (h : Martingale coin f) (u : f [] = 1)
    (w : Word) : f w ≤ 2^w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [u]
  | append_singleton w b ih =>
    simp only [List.length_append, List.length_singleton, pow_succ]
    cases b <;> linarith [h.double w, h.nonneg (w ++ [false]), h.nonneg (w ++ [true])]

namespace Valid

theorem cohort_nonneg (h : Valid d) (w : Word) (k : ℕ) : 0 ≤ cohort d k w :=
  Finset.sum_nonneg fun e _ => div_nonneg ((h.fair k e).nonneg w) (by positivity)

theorem pool_fair (h : Valid d) (n : ℕ) (w : Word) :
    pool d n (w ++ [true]) + pool d n (w ++ [false]) = 2 * pool d n w := by
  unfold pool cohort
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_div, (h.fair k e).double, mul_div_assoc]

theorem admission (h : Valid d) (w : Word) : cohort d w.length w ≤ 1 / 2^w.length := by
  let n := w.length
  have l : ((n : ℚ) + 1) ≤ 2^n := by
    exact_mod_cast (show n + 1 ≤ 2^n from Nat.lt_two_pow_self)
  calc
    _ ≤ ∑ _e ∈ Finset.range (n+1), (2:ℚ)^n / 8^n := Finset.sum_le_sum fun e _ =>
      div_le_div_of_nonneg_right ((h.fair n e).max_capital (h.initial n e) w) (by positivity)
    _ = (n+1 : ℚ) * (2^n / 8^n) := by simp
    _ ≤ 2^n * (2^n / 8^n) := mul_le_mul_of_nonneg_right l (by positivity)
    _ = 1 / 2^n := by
      rw [← mul_div_assoc, ← mul_pow, div_eq_div_iff (by positivity) (by positivity), ← mul_pow]
      norm_num

theorem cheaper_step (h : Valid d) (w : Word) :
    total d (w ++ [cheaper d w]) ≤ total d w + 1 / 2^w.length := by
  have e : total d (w ++ [true]) + total d (w ++ [false]) =
      2 * (total d w + cohort d w.length w) := by
    simp only [total, List.length_append, List.length_singleton, h.pool_fair]
    rw [pool, Finset.sum_range_succ, pool]
  by_cases hle : total d (w ++ [true]) ≤ total d (w ++ [false])
  · rw [show cheaper d w = true by simp [cheaper, hle]]
    linarith [h.admission w]
  · rw [show cheaper d w = false by simp [cheaper, hle]]
    linarith [h.admission w]

theorem total_bound (h : Valid d) (n : ℕ) :
    total d (past (follow (cheaper d)) n) + 2 / 2^n ≤ 2 := by
  induction n with
  | zero => norm_num [total, pool]
  | succ n ih =>
    have a := h.cheaper_step (past (follow (cheaper d)) n)
    rw [follow_step (cheaper d), past_length, ← past_succ] at a
    rw [pow_succ, show (2:ℚ)/(2^n * 2) = 1 / 2^n by field_simp]
    linarith [show (2:ℚ) / 2^n = 2 * (1 / 2^n) by ring]

/-- All dates are covered. Before admission the ordinary doubling
bound already suffices. -/
theorem bound (h : Valid d) {e k : ℕ} (he : e ≤ k) (n : ℕ) :
    d k e (past (follow (cheaper d)) n) ≤ 2 * 8^k := by
  let w := past (follow (cheaper d)) n
  have len : w.length = n := past_length ..
  rcases le_or_gt n k with early|late
  · apply ((h.fair k e).max_capital (h.initial k e) w).trans
    rw [len]
    have a : (2:ℚ)^n ≤ 8^k :=
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) early).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    linarith [show (0:ℚ) ≤ 8^k by positivity]
  have a : d k e w / 8^k ≤ cohort d k w := Finset.single_le_sum
    (f := fun i => d k i w / 8^k)
    (fun i _ => div_nonneg ((h.fair k i).nonneg w) (by positivity))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have b : cohort d k w ≤ total d w :=
    Finset.single_le_sum (f := fun j => cohort d j w) (fun j _ => h.cohort_nonneg w j)
      (Finset.mem_range.mpr (by omega))
  have c : total d w ≤ 2 := (le_add_of_nonneg_right (by positivity)).trans (h.total_bound n)
  exact (div_le_iff₀ (by positivity : (0:ℚ) < 8^k)).mp (a.trans (b.trans c))

theorem avoids (h : Valid d) {e k : ℕ} (he : e ≤ k) : ¬ Wins (d k e) (follow (cheaper d)) := by
  intro hw
  obtain ⟨n, hn⟩ := hw (2 * 8^k)
  exact hn.not_ge (h.bound he n)

end Valid

end Rati.LogicalInduction.Forecast
