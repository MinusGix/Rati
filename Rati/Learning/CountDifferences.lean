/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinCriterion

/-!
# Smoothing by the genuine sample

A binomial average controls one finite difference. Two independent
averages control the second difference at the reciprocal of the
variance. This also works for a rare success probability.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.Rare
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {P Q : ProbDist Bool ℝ} {n m : ℕ} {F : ℝ → ℝ} {d t : ℝ}

def avg (P : ProbDist Bool ℝ) (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  (P.iid n).expect (fun w => F (x + count w))

def diff (F : ℝ → ℝ) (x : ℝ) := F (x+1) - F x

theorem avg_add (P : ProbDist Bool ℝ) (m n : ℕ) (F : ℝ → ℝ) :
    avg P (m+n) F = avg P m (avg P n F) := by
  funext x
  suffices he : ∀ w : Word (m+n), count w =
      count ((Fin.appendEquiv m n).symm w).1 + count ((Fin.appendEquiv m n).symm w).2 by
    unfold avg
    simp_rw [he, ← add_assoc]
    exact add_law P (fun u v => F (x + count u + count v))
  intro w
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv m n).surjective w
  simp [count, Fin.sum_univ_add, Fin.appendEquiv]

theorem avg_swap (P Q : ProbDist Bool ℝ) (m n : ℕ) (F : ℝ → ℝ) :
    avg P m (avg Q n F) = avg Q n (avg P m F) := by
  funext x
  unfold avg
  rw [expect_swap _ _ (fun u v => F (x + count u + count v))]
  refine expect_congr _ fun v => expect_congr _ fun u => ?_
  rw [add_right_comm x]

theorem avg_diff (P : ProbDist Bool ℝ) (n : ℕ) (F : ℝ → ℝ) :
    diff (avg P n F) = avg P n (diff F) := by
  funext x
  simp only [avg,diff,expect_sub,add_right_comm x 1]

theorem avg_bound (P : ProbDist Bool ℝ) (n : ℕ) (hf : ∀ x, |F x| ≤ d) (x : ℝ) :
    |avg P n F x| ≤ d := by
  rw [avg,abs_le]
  exact ⟨((P.iid n).expect_const (-d)).symm.le.trans
    ((P.iid n).expect_mono fun _ => (abs_le.mp (hf _)).1),
    ((P.iid n).expect_mono fun _ => (abs_le.mp (hf _)).2).trans_eq
      ((P.iid n).expect_const d)⟩

theorem diff_bound (P : ProbDist Bool ℝ) (hn : 0 < n)
    (hv : 0 < coinVar (P true)) (hd : 0 < d)
    (hf : ∀ x, |F x| ≤ d) (x : ℝ) :
    |diff (avg P n F) x| ≤ d * (1 / √(n * coinVar (P true))) := by
  have he (s : ℝ) (hs : |s| = 1) : s * avg P n F x ≤ s * avg P n F (x+1) +
      d * (1 / √(n * coinVar (P true))) := by
    have hh := shift_le P (fun y => (s/d) * F (x+y)) (fun y => by
      rw [abs_mul, abs_div, hs, abs_of_pos hd, div_mul_eq_mul_div, one_mul]
      exact (div_le_one hd).mpr (hf _)) hv le_rfl hn
    simp only [expect_const_mul, ← add_assoc, add_right_comm x _ 1] at hh
    have hu := mul_le_mul_of_nonneg_left hh hd.le
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne', mul_add, ← mul_assoc,
      mul_div_cancel₀ _ hd.ne'] at hu
    exact hu
  rw [diff,abs_le]
  constructor <;> linarith only [he 1 (by norm_num),he (-1) (by norm_num)]

theorem curvature (P : ProbDist Bool ℝ) (hn : 0 < n)
    (hf : ∀ x, |F x| ≤ 1) :
    ∃ d : ℝ, 0 ≤ d ∧ n * coinVar (P true) * d ≤ 1 ∧
      ∀ x, |diff (diff (avg P (n+n) F)) x| ≤ d := by
  by_cases hv : 0 < coinVar (P true)
  · let a := 1 / √(n * coinVar (P true))
    have hp : 0 < (n:ℝ) * coinVar (P true) := by positivity
    have ha : 0 < a := by unfold a; positivity
    have he (x : ℝ) : |diff (avg P n F) x| ≤ a := by
      simpa only [one_mul] using diff_bound P hn hv zero_lt_one hf x
    refine ⟨a * a,mul_nonneg ha.le ha.le,?_,fun x => ?_⟩
    · unfold a
      rw [← sq, div_pow, sq_sqrt hp.le, one_pow, mul_one_div, div_self hp.ne']
    rw [avg_add,avg_diff P n (avg P n F)]
    exact diff_bound P hn hv ha he x
  refine ⟨4,by norm_num,?_,fun x => ?_⟩
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n)
      (not_lt.mp hv)]
  rw [diff, diff, diff, abs_le]
  have h (y : ℝ) := abs_le.mp (avg_bound P (n+n) hf y)
  constructor <;> linarith only [(h x).1,(h x).2,(h (x+1)).1,(h (x+1)).2,
    (h (x+1+1)).1,(h (x+1+1)).2]

end Rati.Learning.SampleConversion.Rare
