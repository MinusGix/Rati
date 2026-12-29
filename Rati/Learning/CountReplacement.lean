/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SampleSimulation
import Rati.Math.MovingAverage

/-!
# Comparing bounded sums by replacing one summand at a time

The smooth test error has a term for a small discrepancy in
second moments. This lets a finite pilot supply estimated
variances.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

variable {A B : Type*} [Fintype A] [Fintype B] {P : ProbDist A ℝ} {Q : ProbDist B ℝ}
    {F : ℝ → ℝ} {f : A → ℝ} {g : B → ℝ} {h r e : ℝ}

theorem expect_add_le {u v : A → ℝ} (P : ProbDist A ℝ)
    (he : ∀ i, u i ≤ v i + e) : P.expect u ≤ P.expect v + e := by
  simpa only [expect_add, expect_const] using P.expect_mono he

theorem expect_swap (P : ProbDist A ℝ) (Q : ProbDist B ℝ) (z : A → B → ℝ) :
    P.expect (fun i => Q.expect (z i)) = Q.expect (fun j => P.expect (fun i => z i j)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Peel off one term of an independent sum. -/
theorem sum_succ (P : ProbDist A ℝ) (f : A → ℝ) (F : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    (P.iid (n+1)).expect (fun w => F (x + ∑ j, f (w j))) =
      P.expect (fun i => (P.iid n).expect (fun w => F (x + f i + ∑ j, f (w j)))) := by
  rw [expect, ← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, iid_apply, Fin.prod_univ_succ, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, expect, Finset.mul_sum, mul_assoc, add_assoc]

theorem replace_sum
    (he : ∀ x, P.expect (fun i => F (x + f i)) ≤ Q.expect (fun j => F (x + g j)) + e)
    (n : ℕ) (x : ℝ) :
    (P.iid n).expect (fun w => F (x + ∑ j, f (w j))) ≤
      (Q.iid n).expect (fun w => F (x + ∑ j, g (w j))) + n * e := by
  induction n generalizing x with
  | zero => simp [expect_const]
  | succ n ih =>
    rw [sum_succ, sum_succ]
    refine (expect_add_le P fun i => ih (x + f i)).trans ?_
    rw [expect_swap P (Q.iid n) (fun i w => F (x + f i + ∑ j, g (w j))),
        expect_swap Q (Q.iid n) (fun i w => F (x + g i + ∑ j, g (w j))),
        Nat.cast_succ, add_mul, one_mul, add_comm ((n:ℝ) * e), ← add_assoc]
    apply add_le_add_left
    apply expect_add_le
    intro w
    simp_rw [add_right_comm x _ (∑ j, g (w j))]
    exact he _

open Rati.Math.MovingAverage

/-- Compare the first two Taylor terms and bound both remainders. -/
theorem compare_one (hh : 0 < h) (hc : Continuous F) (hb : ∀ t, |F t| ≤ 1)
    (hf : ∀ i, |f i| ≤ r) (hg : ∀ j, |g j| ≤ r)
    (hm : P.expect f = Q.expect g) (x : ℝ) :
    P.expect (fun i => smooth h F (x + f i)) ≤ Q.expect (fun j => smooth h F (x + g j)) +
      (2 / h ^ 2 * |P.expect (fun i => f i ^ 2) - Q.expect (fun j => g j ^ 2)| +
        16 / h ^ 3 * r ^ 3) := by
  obtain ⟨a,b,hb',ht⟩ := smooth_quadratic hh hc hb x
  let Z (y) := smooth h F x + a * y + b * y ^ 2
  have hp := expect_add_le (v := fun i => Z (f i)) P
    (fun i => sub_le_iff_le_add'.mp (abs_le.mp (ht r (f i) (hf i))).2)
  have hq := expect_add_le (u := fun j => Z (g j)) (v := fun j => smooth h F (x + g j))
      (e := 8 / h ^ 3 * r ^ 3) Q (fun j => by
        rw [← sub_le_iff_le_add']
        exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (ht r (g j) (hg j))))
  have hmul := le_trans (le_abs_self (b *
      (P.expect (fun i => f i ^ 2) - Q.expect (fun j => g j ^ 2))))
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hb' (abs_nonneg _)))
  simp only [Z, expect_add, expect_const, expect_const_mul, hm] at hp hq
  rw [show 16 / h ^ 3 = 2 * (8 / h ^ 3) by ring]
  linarith only [hp, hq, hmul]

end Rati.Learning.CountSimulation
