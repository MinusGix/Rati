/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IteratedLog

/-! # Geometric epochs in log information

An epoch runs from exp(10a) to exp(20a), with a doubling
at each step. Its length on the log clock is proportional to a.
The natural crossing series has terms a z exp(-z²/2), where z is
a standardized score threshold.
-/

noncomputable section
namespace Rati.Learning.LogEpoch
open Set Filter
open scoped Topology

variable {j i : ℕ} {a z t : ℝ} {S T : ℕ → ℝ}

def width (j : ℕ) := (2 : ℝ) ^ j

def start (j : ℕ) := Real.exp (10 * width j)

theorem width_succ (j : ℕ) : width (j + 1) = 2 * width j := by
  rw [width, pow_succ, mul_comm, width]

theorem one_le_width (j : ℕ) : 1 ≤ width j := one_le_pow₀ (by norm_num)

theorem width_pos (j : ℕ) : 0 < width j := zero_lt_one.trans_le (one_le_width j)

theorem width_top : Tendsto width atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem start_succ (j : ℕ) : start (j + 1) = Real.exp (20 * width j) := by
  rw [start, width_succ, ← mul_assoc]
  norm_num

theorem start_top : Tendsto start atTop atTop :=
  Real.tendsto_exp_atTop.comp (width_top.const_mul_atTop (by norm_num : (0 : ℝ) < 10))

theorem start_strict : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [start_succ, start, Real.exp_lt_exp]
  linarith only [width_pos j]

theorem start_ge (j : ℕ) : 2 ≤ start j :=
  le_trans (by linarith only [one_le_width j]) (Real.add_one_le_exp _)

theorem start_sq (j : ℕ) : start (j + 1) = start j ^ 2 := by
  rw [start_succ, start, sq, ← Real.exp_add]
  congr 1
  ring

theorem start_gap (j : ℕ) : start j + 1 ≤ start (j + 1) := by
  rw [start_sq]
  nlinarith only [start_ge j]

theorem cover (ht : start i ≤ t) : ∃ j ≥ i, t ∈ Ico (start j) (start (j + 1)) := by
  have ht' := (zero_lt_two.trans_le (start_ge i)).trans_le ht
  have h₀ : width i ≤ Real.log t / 10 := by
    rw [le_div_iff₀ (by norm_num), mul_comm, Real.le_log_iff_exp_le ht']
    exact ht
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near ((one_le_width i).trans h₀) one_lt_two
  have h₃ : start j ≤ t := by
    rw [start, ← Real.le_log_iff_exp_le ht', mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mp h₁
  have h₄ : t < start (j + 1) := by
    rw [start, ← Real.log_lt_iff_lt_exp ht', mul_comm]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)).mp h₂
  exact ⟨j, Nat.le_of_lt_succ (start_strict.lt_iff_lt.mp (ht.trans_lt h₄)), h₃, h₄⟩

/-- A coarse bound valid up to and including one step of overshoot.
It absorbs the score at block entry and controls the terminal tilt. -/
theorem coarse (h : LILUpper S T) (ht : ∀ n, 2 ≤ T n) :
    ∀ᶠ n in atTop, ∀ j, T n ≤ start (j + 1) + 1 → S n ^ 2 ≤ 120 * width j * T n := by
  filter_upwards [h 3 (by norm_num)] with n hn j hj
  have hp := zero_lt_two.trans_le (ht n)
  have he : T n ≤ Real.exp (40 * width j) := by
    rw [show (40 : ℝ) = 20 * 2 by norm_num, mul_assoc, ← width_succ, ← start_succ]
    exact hj.trans (start_gap (j + 1))
  have h₁ := Real.log_le_log hp he
  rw [Real.log_exp] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (Real.log_pos (one_lt_two.trans_le (ht n)))
  linarith only [hn, mul_le_mul_of_nonneg_right (h₂.trans
    ((sub_le_self _ zero_le_one).trans h₁)) hp.le]

def rate (a z : ℝ) := a * z * Real.exp (-(z ^ 2 / 2))

theorem rate_pos (ha : 0 < a) (hz : 0 < z) : 0 < rate a z := by unfold rate; positivity

def cost (b : ℝ → ℝ) (j : ℕ) := rate (width j) (b (start j))

end Rati.Learning.LogEpoch
