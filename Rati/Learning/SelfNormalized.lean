/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ClockCancellation

/-! # Standardizing a path by its realized quadratic variation

The increments can have different magnitudes and either sign.
A fixed rescaling in the concentration inequalities is harmless.
The rescaling is removed before computing the limiting moments.
-/

noncomputable section
namespace Rati.Learning.SelfNormalized
open Occupation Real Filter Finset
open scoped Topology

variable {x : ℕ → ℝ} {c : ℝ}

def clock (x : ℕ → ℝ) (n : ℕ) := 2 + ∑ i ∈ range n, x i ^ 2

def value (x : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range n, x i) / √(clock x n)

def jump (x : ℕ → ℝ) (i : ℕ) := x i / √(clock x i)

def logStep (x : ℕ → ℝ) (i : ℕ) := log (clock x (i + 1)) - log (clock x i)

def transform (c : ℝ) (x : ℕ → ℝ) (k i : ℕ) := (c * value x i) ^ k * jump x i

theorem clock_ge (x : ℕ → ℝ) (i : ℕ) : 2 ≤ clock x i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem clock_pos (x : ℕ → ℝ) (i : ℕ) : 0 < clock x i :=
  zero_lt_two.trans_le (clock_ge x i)

theorem clock_succ (x : ℕ → ℝ) (i : ℕ) : clock x (i + 1) = clock x i + x i ^ 2 := by
  rw [clock, clock, sum_range_succ, add_assoc]

theorem jump_sq (x : ℕ → ℝ) (i : ℕ) : clock x i * jump x i ^ 2 = x i ^ 2 := by
  rw [jump, div_pow, sq_sqrt (clock_pos x i).le, mul_div_cancel₀ _ (clock_pos _ _).ne']

theorem step (x : ℕ → ℝ) (i : ℕ) : clock x (i + 1) = clock x i * (1 + jump x i ^ 2) := by
  rw [clock_succ, mul_add, mul_one, jump_sq]

theorem value_step (x : ℕ → ℝ) (i : ℕ) :
    value x (i + 1) * factor (jump x) i = value x i + jump x i := by
  rw [value, value, step, sqrt_mul (clock_pos x i).le, factor, ← div_div,
    div_mul_cancel₀ _ (by positivity), sum_range_succ, add_div, jump]

theorem log_clock (hb : ∀ i, |x i| ≤ 1) (hg : Tendsto (clock x) atTop atTop) :
    LogClock (clock x) (jump x) := by
  refine ⟨clock_ge _, hg, step _, fun i => ?_⟩
  rw [jump_sq]
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb i) 2

theorem logStep_eq (hc : LogClock (clock x) (jump x)) : logStep x = tick (jump x) :=
  funext fun i => (hc.tick_eq i).symm

theorem small (hc : LogClock (clock x) (jump x)) (hp : c ≠ 0)
    (hz : Controlled (clock x) (fun n => c * value x n)) : Small (value x) (jump x) := by
  intro k
  have he := (hc.light hz k).div_const (c ^ k)
  rw [zero_div] at he
  refine he.congr fun n => ?_
  rw [mul_pow, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ hp)]

theorem endpoint (hc : LogClock (clock x) (jump x)) (hp : c ≠ 0)
    (hz : Controlled (clock x) (fun n => c * value x n)) (k : ℕ) :
    Tendsto (fun n => value x n ^ k / mass (tick (jump x)) n) atTop (𝓝 0) := by
  have he := (hc.end_small hz k).div_const (c ^ k)
  rw [zero_div] at he
  refine he.congr fun n => ?_
  rw [mul_pow, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hp)]

theorem cancel (hc : LogClock (clock x) (jump x)) (hp : c ≠ 0)
    (hz : Controlled (clock x) (fun n => c * value x n)) (k : ℕ)
    {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ n, (c * ∑ i ∈ range n, transform c x k i) ^ 2 ≤
      clock (transform c x k) n * (a + 3 * log (log (clock (transform c x k) n)))) :
    Tendsto (fun n => (∑ i ∈ range n, value x i ^ k * jump x i) / mass (tick (jump x)) n)
      atTop (𝓝 0) := by
  have he := (hc.negligible hz (k := k) (clock_succ (transform c x k)) (clock_ge _) ha hm)
    |>.div_const (c * c ^ k)
  rw [zero_div] at he
  refine he.congr fun n => ?_
  have hh (i : ℕ) : transform c x k i = c ^ k * (value x i ^ k * jump x i) := by
    rw [transform, mul_pow, mul_assoc]
  simp only [hh, ← mul_sum]
  rw [← mul_assoc c, mul_div_assoc (c * c ^ k),
    mul_div_cancel_left₀ _ (mul_ne_zero hp (pow_ne_zero _ hp))]

end Rati.Learning.SelfNormalized
