/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountSmoothing

/-!
# Grouping independent samples before comparing counts

A simulation can predict a block of several target hits using a
real score from a different number of inputs. This allows ratios
of sample sizes that are not integers.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

open Rati.Math.MovingAverage

variable {A B : Type*} [Fintype A] [Fintype B] {h v r : ℝ} {a b n : ℕ}

def blocks (a n : ℕ) : (Fin (n * a) → A) ≃ (Fin n → Fin a → A) :=
  (Equiv.piCongrLeft' (fun _ => A) finProdFinEquiv.symm).trans (Equiv.curry _ _ _)

theorem block_law (P : ProbDist A ℝ) (F : (Fin n → Fin a → A) → ℝ) :
    (P.iid (n * a)).expect (fun w => F (blocks a n w)) = ((P.iid a).iid n).expect F := by
  rw [expect, expect, ← (blocks a n).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he : P.iid (n * a) w = (P.iid a).iid n (blocks a n w) := by
    simp only [iid_apply]
    rw [← finProdFinEquiv.prod_comp (fun i => P (w i)), Fintype.prod_prod_type]
    rfl
  rw [he]

theorem count_blocks (w : Word (n * b)) :
    count w = ∑ i, count (blocks b n w i) := by
  unfold count
  rw [← finProdFinEquiv.sum_comp (fun i => hit (w i)), Fintype.sum_prod_type]
  rfl

theorem add_law (P : ProbDist A ℝ) (F : (Fin a → A) → (Fin b → A) → ℝ) :
    (P.iid (a + b)).expect (fun w =>
      F ((Fin.appendEquiv a b).symm w).1 ((Fin.appendEquiv a b).symm w).2) =
        (P.iid a).expect (fun x => (P.iid b).expect (F x)) := by
  rw [expect, ← (Fin.appendEquiv a b).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change P.iid (a + b) (Fin.append x y) * F x y = _
  simp only [iid_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right, mul_assoc]

theorem joint_law (P : ProbDist A ℝ) (Q : ProbDist B ℝ) (F : (Fin n → A × B) → ℝ) :
    (P.iid n).expect (fun x => (Q.iid n).expect (fun y => F (fun i => (x i, y i)))) =
      ((P.prod Q).iid n).expect F := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => B)).symm
  rw [expect, expect, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [expect, iid_apply, Finset.mul_sum, ProbDist.prod_apply, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc]
  rfl

theorem count_bound (w : Word b) : |count w| ≤ b := by
  rw [count_eq, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem compare_count (P : ProbDist A ℝ) (Q : ProbDist Bool ℝ) (f : A → ℝ)
    (hm : P.expect f = b * Q true) (hf : ∀ i, |f i| ≤ r) (hr : (b : ℝ) ≤ r)
    (hv : 0 < v) (ha : v ≤ coinVar (Q true)) (hn : 0 < n * b) (hh : 0 < h)
    {z : Word (n * b) → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) :
    (Q.iid (n * b)).expect z ≤
      (P.iid n).expect (fun w =>
        (render (shuffle (n * b)) hh (∑ i, f (w i))).expect z) +
      (3 * h / √((n * b:ℕ) * v) + n * (2 / h ^ 2 *
        |(Q.iid b).expect (fun w => count w ^ 2) - P.expect (fun i => f i ^ 2)| +
        16 / h ^ 3 * r ^ 3)) := by
  have ht := smooth_true Q hz hv ha hn hh
  simp_rw [count_blocks (n := n) (b := b)] at ht
  rw [block_law Q (fun w => smooth h (lookup z) (∑ i, count (w i)))] at ht
  have he := replace_sum (compare_one hh (lookup_cont z) (lookup_bound hz)
    (fun w : Word b => (count_bound w).trans hr) hf ((count_mean Q b).trans hm.symm)) n 0
  simp only [zero_add] at he
  simp_rw [render_expect, ← show lookup z = (fun t => (blend (shuffle (n * b)) t).expect z)
    from rfl]
  rw [add_comm (3 * h / _), ← add_assoc]
  exact ht.trans (add_le_add_left he _)

end Rati.Learning.CountSimulation
