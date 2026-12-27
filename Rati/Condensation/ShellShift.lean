/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellMode
import Rati.Condensation.TrimMean

/-!
# Moving a count to offset a likelihood fluctuation

With at least c n adjustable positions, changing the target
log likelihood by O(n √u) costs only O(n u) beyond the target.
The discrete rounding and the extra factor two for the trimmed
density are included in the bound.
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

open Marginal

variable {n r m k : ℕ} {η c D q v L H : ℝ}

def radius (D q : ℝ) := D / slope q + 1

private theorem one_sqrt (s : Scale n r η) : 1 ≤ n * √(modulus η) := by
  have z := zero_le_one.trans s.one
  have j := nonneg_of_mul_nonneg_right z (zero_lt_one.trans_le s.one_n)
  have l := one_le_mul_of_one_le_of_one_le s.one_n s.one
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow,mul_pow,sq_sqrt j,pow_two,mul_assoc]
  exact l

private theorem count_window (s : Scale n r η) (p : q ∈ Ioo (0 : ℝ) 1)
    (u : c * n ≤ m) (b : |v - m * q| ≤ n * D * √(modulus η) / slope q)
    (a : radius D q * √(modulus η) < c * min q (1 - q)) :
    ∃ k : ℕ, 0 < k ∧ k < m ∧ v ≤ k ∧ (k : ℝ) < v + 1 ∧
      |(k : ℝ) - m * q| ≤ n * radius D q * √(modulus η) := by
  have e := mul_lt_mul_of_pos_left a (zero_lt_one.trans_le s.one_n)
  have t := le_min p.1.le (sub_nonneg.mpr p.2.le)
  have w : |v - m * q| + 1 < m * min q (1 - q) := by
    refine lt_of_le_of_lt (add_le_add b (one_sqrt s)) ?_
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right u t)
    unfold radius at e
    convert e using 1 <;> ring
  have o : 0 < v := by
    have z := w.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg m))
    linarith only [z,neg_le_abs (v - m * q)]
  have k := Nat.ceil_lt_add_one o.le
  have l' := Nat.le_ceil v
  refine ⟨⌈v⌉₊,Nat.cast_pos.mp (o.trans_le l'),(Nat.cast_lt (α := ℝ)).mp ?_,l',k,?_⟩
  · have z := w.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m))
    linarith only [z,k,le_abs_self (v - m * q)]
  refine (abs_sub_le (⌈v⌉₊ : ℝ) v (m * q)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr l')]
  unfold radius
  rw [div_eq_mul_inv] at b ⊢
  linarith only [k,b,one_sqrt s]

private theorem quadratic (s : Scale n r η) (a : 0 < c) (p : q ∈ Ioo (0 : ℝ) 1)
    (u : c * n ≤ m) (b : |(k : ℝ) - m * q| ≤ n * D * √(modulus η)) :
    (k - m * q)^2 / (m * q * (1 - q)) ≤
      D^2 / (c * q * (1 - q)) * (n * modulus η) := by
  have v := zero_lt_one.trans_le s.one_n
  have j := nonneg_of_mul_nonneg_right (zero_le_one.trans s.one) v
  have g := p.1
  have w := sub_pos.mpr p.2
  have z := sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2
  rw [mul_pow,sq_sqrt j] at z
  have den := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u g.le) w.le
  refine (div_le_div₀ (by positivity) z (by positivity) den).trans_eq ?_
  field_simp

structure Shift (m k : ℕ) (q L H U : ℝ) : Prop where
  range : k ≤ m
  attain : H ≤ L + m * level q + (k - m * q) * slope q
  cost : log 2 + L + log (factor m k) ≤ H + U

def adjustmentCost (c D q : ℝ) :=
  3 + slope q + radius D q ^ 2 / (c * q * (1 - q))

theorem adjustment_pos (a : 0 < c) (p : q ∈ Ioo (0 : ℝ) 1)
    (l : 0 < slope q) (D : ℝ) : 0 < adjustmentCost c D q := by
  have := p.1
  have := sub_pos.mpr p.2
  unfold adjustmentCost
  positivity

theorem shift (s : Scale n r η) (a : 0 < c) (p : q ∈ Ioo (0 : ℝ) 1)
    (l : 0 < slope q) (u : c * n ≤ m) (h : m ≤ n)
    (b : |L + m * level q - H| ≤ n * D * √(modulus η))
    (e : radius D q * √(modulus η) < c * min q (1 - q)) :
    ∃ k, Shift m k q L H (adjustmentCost c D q * (n * modulus η)) := by
  let v := m * q + (H - (L + m * level q)) / slope q
  have r' : |v - m * q| ≤ n * D * √(modulus η) / slope q := by
    rw [show v - m * q = _ from add_sub_cancel_left _ _,abs_div,abs_of_pos l,abs_sub_comm]
    exact div_le_div_of_nonneg_right b l.le
  obtain ⟨k,i,j,t,z,B⟩ := count_window s p u r' e
  have cut : v * slope q = m * q * slope q + (H - (L + m * level q)) := by
    unfold v
    rw [add_mul,div_mul_cancel₀ _ l.ne']
  refine ⟨k,j.le,by linarith only [cut,mul_le_mul_of_nonneg_right t l.le],?_⟩
  have r : log (m + 1 : ℝ) ≤ log 2 + log n := by
    rw [← log_mul two_ne_zero (zero_lt_one.trans_le s.one_n).ne']
    exact log_le_log (by positivity) (by linarith only [Nat.cast_le (α := ℝ) |>.mpr h,s.one_n])
  unfold adjustmentCost
  linarith only [cut,mul_lt_mul_of_pos_right z l,r,s.log_two,s.log_n,
    factor_bound p i j,quadratic s a p u B,mul_le_mul_of_nonneg_left s.one l.le]

end Rati.Condensation.Law.Shell
