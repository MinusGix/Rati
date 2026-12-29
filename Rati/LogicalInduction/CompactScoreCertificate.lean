/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreTiming

/-!
# Finite-horizon data for exact positive mixtures

The certificate for score i is a natural number bounding its cumulative
cost relative to one plus a finite pool's cost, on every unit stream.
A certificate gives explicit mixture coefficients. Any exact mixture in
turn yields a certificate by scaling the denominators of its coefficients.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open scoped Groups.Program

variable {a x : ℕ → ℚ} {w : ℕ → ℕ → ℚ} {k m n : ℕ} {M : ℕ → ℕ}

def Exact (w : ℕ → ℕ → ℚ) (a : ℕ → ℚ) :=
  ∀ x, UnitRange x → (Pass (blend a w) x ↔ PassAll w x)

def Certificate (w : ℕ → ℕ → ℚ) (k : ℕ) (M : ℕ → ℕ) :=
  ∀ i, Budget (pool w k) (w i) (M i : ℚ)

def shares (M : ℕ → ℕ) := portion (fun i => (M i : ℚ))

theorem Certificate.mixture (h : Weights w) (cert : Certificate w k M) :
    Positive (shares M) ∧ Exact w (shares M) := by
  obtain ⟨pos, ok⟩ := allocate h (h.nonneg k) (B := fun i => (M i : ℚ)) cert
  refine ⟨pos, fun x unit => ⟨pos.covers h unit, fun all => ?_⟩⟩
  exact ok.controls.transfer (pos.valid h) unit ((pool_iff h unit).mpr fun _ _ => all _)

private theorem item (h : Weights w) (p : Positive a) (unit : UnitRange x) (i t : ℕ) :
    w i t * x t ≤ (if t < i then 1 else 0) + (a i).den * (blend a w t * x t) := by
  have pay : 0 ≤ (a i).den * (blend a w t * x t) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (p.valid h _).1 (unit _).1)
  split
  · exact ((mul_le_of_le_one_right (h i t).1 (unit t).2).trans (h i t).2).trans
      (le_add_of_nonneg_right pay)
  next late =>
    have le : a i * w i t ≤ blend a w t :=
      single_le_sum (f := fun j => a j * w j t)
        (fun _ _ => mul_nonneg (p.pos _).le (h _ _).1)
        (mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp late)))
    have high : 1 ≤ (a i).den * a i := by
      rw [mul_comm, Rat.mul_den_eq_num]
      have pos := Rat.num_pos.mpr (p.pos i)
      exact_mod_cast (show (1 : ℤ) ≤ (a i).num by omega)
    rw [zero_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (unit t).1
    refine (le_mul_of_one_le_left (h i t).1 high).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)

private theorem charge_bound (h : Weights w) (p : Positive a) (unit : UnitRange x)
    (i n : ℕ) :
    ∑ t ∈ range n, w i t * x t ≤ i + (a i).den * ∑ t ∈ range n, blend a w t * x t := by
  apply (sum_le_sum fun t _ => item h p unit i t).trans
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add ?_ le_rfl
  have sub : (range n).filter (fun t => t < i) ⊆ range i :=
    fun _ ht => mem_range.mpr (mem_filter.mp ht).2
  rw [← sum_filter]
  simpa using (sum_le_sum_of_subset_of_nonneg (f := fun _ => (1 : ℚ)) sub
    fun _ _ _ => zero_le_one)

def sizes (a : ℕ → ℚ) (K i : ℕ) := i + (a i).den * K

theorem Exact.certificate (h : Weights w) (p : Positive a) (law : Exact w a) :
    ∃ k K, Certificate w k (sizes a K) := by
  obtain ⟨k, cover⟩ := (implication_iff h (p.valid h)).mp fun _ unit => (law _ unit).mpr
  obtain ⟨L, budget⟩ := cover.budget (h.nonneg k)
  obtain ⟨K, ge⟩ := exists_nat_ge L
  refine ⟨k, K, fun i => ⟨Nat.cast_nonneg _, fun x unit n => ?_⟩⟩
  apply (charge_bound h p unit i n).trans
  let A := (∑ t ∈ range n, pool w k t * x t) + 1
  have up : 1 ≤ A := le_add_of_nonneg_left
    (sum_nonneg fun _ _ => mul_nonneg (h.nonneg _ _) (unit _).1)
  have le := (budget.cap _ unit n).trans (mul_le_mul_of_nonneg_right ge (zero_le_one.trans up))
  rw [sizes, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc]
  exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) up)
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))

end Score

end Rati.LogicalInduction.Compact
