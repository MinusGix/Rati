/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith

/-!
# Size of exact rational accounts

Charge the larger binary field plus one bit. This is within a constant
factor of a self-delimiting encoding of the reduced fraction. Each sum or
product fits in the combined charge on its two inputs. The same estimate
then applies to every partial reduction of a list.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

def width (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size + 1

theorem size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_mul (m n : ℕ) : (m*n).size ≤ m.size + n.size := by
  rw [Nat.size_le, pow_add]
  exact (Nat.mul_le_mul_right n (Nat.lt_size_self m).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self n) (by positivity))

theorem size_add (m n : ℕ) : (m+n).size ≤ max m.size n.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := Nat.size_le.mp (le_max_left m.size n.size)
  have h2 := Nat.size_le.mp (le_max_right m.size n.size)
  omega

theorem width_add (p q : ℚ) : width (p+q) ≤ width p + width q := by
  have hu := Nat.size_le_size (Int.natAbs_ediv_le_natAbs
    (p.num * q.den + q.num * p.den)
    (((p.num * q.den + q.num * p.den).natAbs.gcd (p.den * q.den) : ℕ) : ℤ))
  rw [← Rat.num_add] at hu
  have ha := (Nat.size_le_size (Int.natAbs_add_le (p.num * q.den) (q.num * p.den))).trans
    (size_add _ _)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
  have hd : (p+q).den.size ≤ p.den.size + q.den.size := by
    rw [Rat.den_add]
    exact (Nat.size_le_size (Nat.div_le_self ..)).trans (size_mul ..)
  unfold width
  have := size_mul p.num.natAbs q.den
  have := size_mul q.num.natAbs p.den
  omega

theorem width_mul (p q : ℚ) : width (p*q) ≤ width p + width q := by
  have hu : (p*q).num.natAbs.size ≤ p.num.natAbs.size + q.num.natAbs.size := by
    rw [Rat.num_mul]
    apply (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans
    rw [Int.natAbs_mul]
    exact size_mul ..
  have hd : (p*q).den.size ≤ p.den.size + q.den.size := by
    rw [Rat.den_mul]
    exact (Nat.size_le_size (Nat.div_le_self ..)).trans (size_mul ..)
  unfold width
  omega

theorem width_inv (q : ℚ) : width q⁻¹ ≤ width q := by
  have hu : q⁻¹.num.natAbs.size ≤ q.den.size := by
    rw [Rat.num_inv, Int.natAbs_mul, Int.natAbs_natCast]
    apply Nat.size_le_size
    have h : q.num.sign.natAbs ≤ 1 := by
      rcases Int.sign_trichotomy q.num with h|h|h <;> simp [h]
    simpa using Nat.mul_le_mul_right q.den h
  have hd : q⁻¹.den.size ≤ max q.num.natAbs.size q.den.size := by
    rw [Rat.den_inv]
    split
    · exact (Nat.size_le_size q.den_pos).trans (le_max_right ..)
    · exact le_max_left ..
  exact Nat.add_le_add_right (max_le (hu.trans (le_max_right ..)) hd) 1

theorem width_sum (a : List ℚ) : width a.sum ≤ (a.map width).sum + 2 := by
  induction a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (width_add ..).trans (by omega)

theorem width_prod (a : List ℚ) : width a.prod ≤ (a.map width).sum + 2 := by
  induction a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (width_mul ..).trans (by omega)

end Rati.LogicalInduction.BitCost
