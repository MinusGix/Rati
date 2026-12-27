/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellTarget

/-!
# A common likelihood bound for all the chosen binomial layers
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

open Filter Topology

variable {n m k : ℕ} {γ q : ℝ}

theorem tangent (a : Parameters γ q) (h : (k : ℝ) ≤ goal γ q n m) :
    m * level q + (k-m*q) * slope q ≤ n * (γ * level q) + 8 * slope q := by
  have y : adjustment q * slope q = level q := div_mul_cancel₀ _ a.positive.ne'
  unfold goal at h
  linarith only [mul_le_mul_of_nonneg_right h a.positive.le,
    congrArg (fun z => ((m:ℝ) - n*γ) * z) y]

private theorem distance_bound (b : Ready γ q n) (a : Parameters γ q)
    (w : window γ n m) (h : (k : ℝ) ∈ Icc (goal γ q n m - 1) (goal γ q n m)) :
    (k - m*q)^2 ≤ 164 * (n:ℝ) * logSize n := by
  have v : |(k : ℝ)-m*q| ≤ 8 + 3*n*width n := by
    obtain ⟨l,u⟩ := abs_le.mp ((shift_le a _).trans w)
    unfold goal at h
    rw [abs_le]
    constructor <;> linarith only [l,u,h.1,h.2]
  have t := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at t
  have j : (1:ℝ) ≤ n := by exact_mod_cast b.pos
  have z := one_le_mul_of_one_le_of_one_le j (logSize_one b.pos)
  have l := congrArg (fun y => (n:ℝ)*y) (width_sq b.pos)
  linarith only [l,z,t,sq_nonneg (8 - 3 * n * width n)]

theorem quadratic_bound (b : Ready γ q n) (a : Parameters γ q)
    (w : window γ n m) (h : (k : ℝ) ∈ Icc (goal γ q n m - 1) (goal γ q n m)) :
    (k-m*q)^2 / (m*q*(1-q)) ≤ 328 / (γ*q*(1-q)) * logSize n := by
  have y := b.many a w
  have v := a.active.1
  have u := a.bias.1
  have t := sub_pos.mpr a.bias.2
  have r : (0:ℝ) < n := Nat.cast_pos.mpr b.pos
  have l : 0 < (n:ℝ) * γ / 2 * q * (1-q) := by positivity
  have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right y u.le) t.le
  have z : 0 ≤ 164 * (n:ℝ) * logSize n :=
    mul_nonneg (by positivity) (zero_le_one.trans (logSize_one b.pos))
  refine le_trans (div_le_div₀ z (distance_bound b a w h) l j) ?_
  exact le_of_eq (by field_simp; ring)

def fee (γ q : ℝ) := 1 + 8 * slope q + 328 / (γ*q*(1-q))

theorem Parameters.fee_pos (a : Parameters γ q) : 0 < fee γ q := by
  have := a.active.1
  have := a.bias.1
  have := a.positive
  have := sub_pos.mpr a.bias.2
  unfold fee
  positivity

def budget (γ q : ℝ) (n : ℕ) := exp (n * (γ * level q) + fee γ q * logSize n)

theorem budget_one (a : Parameters γ q) (l : 0 < n) : 1 ≤ budget γ q n :=
  one_le_exp_iff.mpr (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg a.active.1.le a.lower))
    (mul_nonneg a.fee_pos.le (zero_le_one.trans (logSize_one l))))

theorem log_count_le (l : 0 < n) (e : m ≤ n) : log (m+1 : ℝ) ≤ logSize n := by
  have j : (1:ℝ) ≤ n := by exact_mod_cast l
  have u : (0:ℝ) < n := zero_lt_one.trans_le j
  refine (log_le_log (by positivity) (show (m+1 : ℝ) ≤ 2*n by
    linarith only [j,show (m:ℝ) ≤ n by exact_mod_cast e])).trans ?_
  rw [log_mul two_ne_zero u.ne',logSize]
  linarith only [log_le_sub_one_of_pos zero_lt_two]

theorem quota_price (b : Ready γ q n) (a : Parameters γ q) (e : m ≤ n) (w : window γ n m) :
    factor m (quota γ q n m) ≤ budget γ q n := by
  obtain ⟨u,v,h⟩ := quota_spec b a w
  apply (log_le_log_iff (factor_pos v.le) (exp_pos _)).mp
  rw [log_exp,fee]
  linarith only [factor_bound a.bias u v,tangent a h.2,log_count_le b.pos e,
    quadratic_bound b a w h,le_mul_of_one_le_right a.positive.le (logSize_one b.pos)]

end Rati.Condensation.Law.Shell
