/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FiniteSample

/-! # Finite block laws of a stationary sequence

Consistency under dropping either end is all we use.
The blocks may assign zero mass to some strings. No law
on infinite paths is needed.
-/

noncomputable section
namespace Rati.Learning.RecordKL
open Real

variable {E : Type*} [Fintype E] {p : ProbDist E ℝ}
    {Q : (n : ℕ) → ProbDist (Fin n → E) ℝ} {n i j m k : ℕ}

abbrev prepend (a : E) (w : Fin n → E) := Fin.cons (α := fun _ => E) a w
abbrev append (w : Fin n → E) (a : E) := Fin.snoc (α := fun _ => E) w a

structure Stationary (Q : (n : ℕ) → ProbDist (Fin n → E) ℝ) : Prop where
  left : ∀ n w, (∑ a, Q (n + 1) (prepend a w)) = Q n w
  right : ∀ n w, (∑ a, Q (n + 1) (append w a)) = Q n w

theorem sum_prepend (f : (Fin (n + 1) → E) → ℝ) :
    ∑ w, f w = ∑ w : Fin n → E, ∑ a, f (prepend a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => E)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem sum_append (f : (Fin (n + 1) → E) → ℝ) :
    ∑ w, f w = ∑ w : Fin n → E, ∑ a, f (append w a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => E)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem iid_prepend (p : ProbDist E ℝ) (a : E) (w : Fin n → E) :
    p.iid (n + 1) (prepend a w) = p a * p.iid n w := by
  simp only [prepend, ProbDist.iid_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem iid_append (p : ProbDist E ℝ) (w : Fin n → E) (a : E) :
    p.iid (n + 1) (append w a) = p.iid n w * p a := by
  simp only [append, ProbDist.iid_apply, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]

theorem stationary_iid (p : ProbDist E ℝ) : Stationary p.iid := by
  constructor
  · intro n w
    simp only [iid_prepend, ← Finset.sum_mul, p.sum_eq_one, one_mul]
  intro n w
  simp only [iid_append, ← Finset.mul_sum, p.sum_eq_one, mul_one]

theorem Stationary.tail_pos (h : Stationary Q) (w : Fin n → E) (a : E)
    (ha : Q (n + 1) (prepend a w) ≠ 0) : 0 < Q n w := by
  rw [← h.left n w]
  exact (lt_of_le_of_ne ((Q _).nonneg _) (Ne.symm ha)).trans_le
    (Finset.single_le_sum (f := fun b => Q (n + 1) (prepend b w))
      (fun _ _ => (Q _).nonneg _) (Finset.mem_univ _))

end Rati.Learning.RecordKL
