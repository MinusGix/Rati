/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BernsteinCount

/-!
# Reading a layer from a weighted sum of words
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Finset
variable {n j k : ℕ} {P : ℤ[X]}

theorem layer_C_mul (a : ℤ) (P : ℤ[X]) (n k : ℕ) :
    layer n k (C a * P) = a * layer n k P := by
  simp only [layer, coeff_C_mul, Finset.mul_sum, mul_assoc]

theorem atom_degree (l : j ≤ n) : (atom n j).natDegree ≤ n := by
  have v : (1 - X : ℤ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  unfold atom
  exact natDegree_mul_le.trans ((add_le_add (natDegree_pow_le.trans
    (Nat.mul_le_mul_left j v)) (natDegree_X_pow (R := ℤ) (n-j)).le).trans (by omega))

/-- Extract the coefficient of an individual layer. -/
theorem layer_atom (l : j ≤ n) (k : ℕ) :
    layer n k (atom n j) = if j = k then 1 else 0 := by
  induction n generalizing j k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero l
    cases k <;> simp [atom,layer_one]
  | succ n ih =>
    cases j with
    | zero =>
      have e : atom (n+1) 0 = X * atom n 0 := by simp [atom,pow_succ']
      rw [e,layer_X_mul,ih (Nat.zero_le _)]
    | succ j =>
      have e : atom (n+1) (j+1) = (1-X) * atom n j := by
        simp [atom,pow_succ',mul_assoc]
      rw [e,layer_complement (atom_degree (Nat.le_of_succ_le_succ l))]
      cases k <;> simp [ih (Nat.le_of_succ_le_succ l)]

end Rati.Condensation.Law.BitPoly
