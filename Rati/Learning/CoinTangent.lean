/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinStationary

/-!
# A tangent lower bound for squared error

Split a total of √n extra counts around any interior center.
The resulting risk is the tangent to the coin variance there,
divided by the square of 1+√n. A competing rule pays at least
this much at some bias, which can depend on the rule.
-/

noncomputable section
namespace Rati.Learning.CoinRisk
open Set Real Filter Topology ProbDist CountSimulation

variable {n : ℕ} {a b s : ℝ}

def loss (Q : ProbDist Bool ℝ) (f : Word n → ℝ) :=
  (Q.iid n).expect fun w => (f w-Q true)^2

theorem comparison (f : Word n → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ Q : ProbDist Bool ℝ, Q true ∈ Ioo (0 : ℝ) 1 ∧
      loss Q f = loss Q (smooth a b (n:=n)) +
        (Q.iid n).expect (fun w => (f w-smooth a b w)^2) := by
  obtain ⟨Q,h,hg⟩ := orthogonal (fun w => f w-smooth a b w) ha hb
  refine ⟨Q,h,?_⟩
  have he (w : Word n) : (f w-Q true)^2 =
      (smooth a b w-Q true)^2 + (f w-smooth a b w)^2 +
        2*((smooth a b w-Q true)*(f w-smooth a b w)) := by ring
  unfold loss
  simp_rw [he]
  rw [expect_add,expect_add,expect_const_mul,hg,mul_zero,add_zero]

theorem strict (ha : 0 < a) (hb : 0 < b) {f : Word n → ℝ} (hne : f ≠ smooth a b) :
    ∃ Q : ProbDist Bool ℝ, Q true ∈ Ioo (0 : ℝ) 1 ∧
      loss Q (smooth a b (n:=n)) < loss Q f := by
  obtain ⟨Q,h,he⟩ := comparison f ha hb
  refine ⟨Q,h,?_⟩
  rw [he,lt_add_iff_pos_right,expect]
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hne
  refine Finset.sum_pos' (fun i _ => mul_nonneg ((Q.iid n).nonneg _) (sq_nonneg _))
    ⟨w,Finset.mem_univ _,mul_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))⟩
  rw [iid_apply]
  refine Finset.prod_pos fun i _ => ?_
  cases w i
  · rw [complement]
    exact sub_pos.mpr h.2
  exact h.1

def centered (s : ℝ) (w : Word n) :=
  smooth (√n*s) (√n*(1-s)) w

theorem tangent (Q : ProbDist Bool ℝ) (hn : 0 < n) (s : ℝ) :
    (1 + √n)^2 * loss Q (centered s (n:=n)) = s^2 + (1-2*s)*Q true := by
  let r := √(n:ℝ)
  let c := r*(s-Q true)
  have hr : r^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : 0 < r := by unfold r; positivity
  have he (w : Word n) :
      r^2*((1+r)^2 * (centered s w-Q true)^2) =
        (count w - n*Q true)^2 + (2*c) * (count w - n*Q true) + c^2 := by
    rw [← mul_pow,← mul_pow,← mul_assoc,show r*(1+r) = n+r by linarith only [hr]]
    have hh : centered s w = (count w+r*s)/(n+r) := by
      unfold centered smooth r
      ring_nf
    rw [hh,mul_sub,mul_div_cancel₀ _ (by positivity)]
    unfold c
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [loss,← expect_const_mul,← expect_const_mul]
  change (Q.iid n).expect (fun w => r^2*((1+r)^2 * (centered s w-Q true)^2)) = _
  simp_rw [he]
  rw [expect_add,expect_add,expect_const_mul,expect_const,count_variance,
    expect_sub,expect_const,count_mean,sub_self,mul_zero,add_zero,← hr]
  unfold coinVar c
  ring

theorem tangent_lower (g : Word n → ℝ) (hn : 0 < n) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ Q : ProbDist Bool ℝ, s^2 + (1-2*s)*Q true ≤ (1+√n)^2 * loss Q g := by
  obtain ⟨Q,_,h⟩ := comparison g
    (mul_pos (sqrt_pos.mpr (show 0 < (n:ℝ) by positivity)) hs.1)
    (mul_pos (sqrt_pos.mpr (show 0 < (n:ℝ) by positivity)) (sub_pos.mpr hs.2))
  refine ⟨Q,?_⟩
  rw [← tangent Q hn s,h]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (((Q.iid n).expect_const 0).symm.le.trans ((Q.iid n).expect_mono fun _ => sq_nonneg _)))
    (sq_nonneg _)

end Rati.Learning.CoinRisk
