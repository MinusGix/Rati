/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountShuffle

/-!
# Effect of a one-place shift on any test of a binomial count

Single out one coordinate in the sum of centered indicators.
Its covariance with the test measures exactly the change due to
that shift. This avoids estimates of individual binomial masses.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

variable {n : ℕ} (Q : ProbDist Bool ℝ)

def coinVar (t : ℝ) := t * (1-t)

theorem complement : Q false = 1 - Q true := by
  have he := Q.sum_eq_one
  rw [Fintype.sum_bool] at he
  linarith

theorem hit_mean : Q.expect hit = Q true := by simp [expect, hit]

theorem hit_variance :
    Q.expect (fun i => (hit i - Q.expect hit) ^ 2) = coinVar (Q true) := by
  rw [hit_mean, expect, Fintype.sum_bool, complement]
  simp [hit, coinVar]
  ring

theorem count_mean (n : ℕ) :
    (Q.iid n).expect count = n * Q true := by
  unfold count
  rw [iid, expect_pi_sum _ (fun _ => hit), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hit_mean]

theorem count_variance (n : ℕ) :
    (Q.iid n).expect (fun w => (count w - n * Q true) ^ 2) = n * coinVar (Q true) := by
  rw [← count_mean Q n, iid]
  unfold count
  rw [variance_pi_sum _ (fun _ => hit), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hit_variance]

theorem exchange (G : ℝ → ℝ) (i j : Fin n) :
    (Q.iid n).expect (fun w => (Q true - hit (w i)) * G (count w)) =
      (Q.iid n).expect (fun w => (Q true - hit (w j)) * G (count w)) := by
  let e := Equiv.swap i j
  let E := Equiv.piCongrLeft' (fun _ : Fin n => Bool) e
  have h (w : Word n) : count (E w) = count w :=
    e.symm.sum_comp (fun t => hit (w t))
  have hp (w : Word n) : Q.iid n (E w) = Q.iid n w :=
    e.symm.prod_comp (fun t => Q (w t))
  rw [expect, ← E.sum_comp, expect]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hp, h]
  simp [E, e]

theorem shift_term (G : ℝ → ℝ) (i : Fin (n + 1)) :
    (Q.iid (n + 1)).expect (fun w => (Q true - hit (w i)) * G (count w)) =
      coinVar (Q true) * (Q.iid n).expect (fun w => G (count w) - G (count w + 1)) := by
  rw [exchange Q G i 0, expect, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm, expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fintype.sum_bool, Fin.consEquiv_apply, iid_apply, Fin.prod_univ_succ, count,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hit,
    Bool.false_eq_true, ↓reduceIte, zero_add, complement, coinVar]
  rw [add_comm (1:ℝ)]
  ring

theorem shift_identity (G : ℝ → ℝ) (n : ℕ) :
    (Q.iid (n + 1)).expect (fun w => (((n : ℝ) + 1) * Q true - count w) * G (count w)) =
      ((n : ℝ) + 1) * coinVar (Q true) *
        (Q.iid n).expect (fun w => G (count w) - G (count w + 1)) := by
  have he (w : Word (n + 1)) :
      (((n : ℝ) + 1) * Q true - count w) * G (count w) =
        ∑ i, (Q true - hit (w i)) * G (count w) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, count]
  simp_rw [he]
  rw [expect_sum _ (fun i w => (Q true - hit (w i)) * G (count w))]
  simp_rw [shift_term]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_assoc]

theorem shift_le (G : ℝ → ℝ) (hg : ∀ t, |G t| ≤ 1)
    {v : ℝ} (hv : 0 < v) (ha : v ≤ coinVar (Q true)) (hn : 0 < n) :
    (Q.iid n).expect (fun w => G (count w)) ≤
      (Q.iid n).expect (fun w => G (count w + 1)) + 1 / √(n * v) := by
  let b := ((n : ℝ) + 1) * coinVar (Q true)
  have hz : 0 < n * v := by positivity
  have hb : n * v ≤ b :=
    mul_le_mul (le_add_of_nonneg_right zero_le_one) ha hv.le (by positivity)
  have hp := hz.trans_le hb
  rw [← sub_le_iff_le_add', ← expect_sub]
  refine le_trans ?_ (one_div_le_one_div_of_le (sqrt_pos.mpr hz) (sqrt_le_sqrt hb))
  apply le_of_mul_le_mul_left _ hp
  rw [show b * (1 / √b) = √b by
    have hs := sqrt_pos.mpr hp
    rw [mul_one_div, div_eq_iff hs.ne', ← sq, sq_sqrt hp.le]]
  unfold b
  rw [← shift_identity]
  let f (w : Word (n + 1)) := count w - ((n : ℝ) + 1) * Q true
  have hm (w : Word (n + 1)) :
      (((n : ℝ) + 1) * Q true - count w) * G (count w) ≤ |f w| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg _)
  refine (((Q.iid (n+1)).expect_mono hm).trans ((Q.iid (n+1)).expect_abs_le_sqrt f)).trans_eq ?_
  unfold f
  simpa only [Nat.cast_succ] using congrArg Real.sqrt (count_variance Q (n+1))

end Rati.Learning.CountSimulation
