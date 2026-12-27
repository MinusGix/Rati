/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellWindow

/-!
# Match the first-order information in every typical count

The source has nγ active positions in expectation. Set the target
number of successes so that the tangent to the information cost
at the desired frequency is independent of the actual count.
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

open Filter Topology

variable {n m k : ℕ} {γ q : ℝ}

structure Parameters (γ q : ℝ) : Prop where
  active : γ ∈ Ioc (0 : ℝ) 1
  bias : q ∈ Ioo (0 : ℝ) 1
  positive : 0 < slope q
  lower : 0 ≤ level q
  upper : level q ≤ slope q

def adjustment (q : ℝ) := level q / slope q

theorem Parameters.shift (a : Parameters γ q) :
    adjustment q ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg a.lower a.positive.le,(div_le_one a.positive).mpr a.upper⟩

def goal (γ q : ℝ) (n m : ℕ) := m*q + 8 - ((m:ℝ) - n*γ) * adjustment q

structure Ready (γ q : ℝ) (n : ℕ) : Prop where
  big : 8 ≤ n
  room : 8 / (n:ℝ) + 3 * width n < γ * min q (1-q) / 2

theorem Parameters.ready (a : Parameters γ q) :
    ∀ᶠ n in atTop, Ready γ q n := by
  have h : 0 < γ * min q (1-q) / 2 :=
    half_pos (mul_pos a.active.1 (lt_min a.bias.1 (sub_pos.mpr a.bias.2)))
  filter_upwards [eventually_ge_atTop 8,width_limit.eventually (gt_mem_nhds h)] with n u v
  exact ⟨u,v⟩

theorem Ready.pos (b : Ready γ q n) : 0 < n := lt_of_lt_of_le (by decide) b.big

theorem Ready.width (b : Ready γ q n) :
    8 + 3 * n * Shell.width n < (n:ℝ) * γ / 2 * min q (1-q) := by
  have h : (0:ℝ) < n := Nat.cast_pos.mpr b.pos
  have k := mul_lt_mul_of_pos_left b.room h
  rw [mul_add,mul_div_cancel₀ _ h.ne'] at k
  linarith only [k]

theorem Ready.many (b : Ready γ q n) (a : Parameters γ q) (w : window γ n m) :
    (n:ℝ) * γ / 2 ≤ m := by
  have v : 0 ≤ (n:ℝ) * γ / 2 := half_pos
    (mul_pos (Nat.cast_pos.mpr b.pos) a.active.1) |>.le
  have h := mul_le_of_le_one_right v ((min_le_left q (1-q)).trans a.bias.2.le)
  linarith only [b.width,h,(abs_le.mp w).1]

theorem Ready.room_for (b : Ready γ q n) (a : Parameters γ q) (w : window γ n m) :
    8 + |(m:ℝ) - n*γ| < m * min q (1-q) :=
  (add_le_add le_rfl w).trans_lt (b.width.trans_le
    (mul_le_mul_of_nonneg_right (b.many a w) (le_min a.bias.1.le (sub_nonneg.mpr a.bias.2.le))))

theorem shift_le (a : Parameters γ q) (z : ℝ) : |z * adjustment q| ≤ |z| := by
  rw [abs_mul,abs_of_nonneg a.shift.1]
  exact mul_le_of_le_one_right (abs_nonneg _) a.shift.2

theorem goal_mem (b : Ready γ q n) (a : Parameters γ q) (w : window γ n m) :
    goal γ q n m ∈ Ico (1 : ℝ) m := by
  have y := b.room_for a w
  have l := mul_le_mul_of_nonneg_left (min_le_left q (1-q)) (Nat.cast_nonneg m)
  have u := mul_le_mul_of_nonneg_left (min_le_right q (1-q)) (Nat.cast_nonneg m)
  obtain ⟨v,t⟩ := abs_le.mp (shift_le a ((m:ℝ)-n*γ))
  unfold goal
  constructor <;> linarith only [y,l,u,v,t]

def quota (γ q : ℝ) (n m : ℕ) := ⌊goal γ q n m⌋₊

theorem quota_spec (b : Ready γ q n) (a : Parameters γ q) (w : window γ n m) :
    0 < quota γ q n m ∧ quota γ q n m < m ∧
      (quota γ q n m : ℝ) ∈ Icc (goal γ q n m - 1) (goal γ q n m) := by
  obtain ⟨l,h⟩ := goal_mem b a w
  have y := Nat.floor_le (zero_le_one.trans l)
  exact ⟨Nat.floor_pos.mpr l,Nat.cast_lt.mp (y.trans_lt h),
    by unfold quota; linarith only [Nat.lt_floor_add_one (goal γ q n m)],y⟩

end Rati.Condensation.Law.Shell
