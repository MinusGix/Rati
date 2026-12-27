/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentAlgebra

/-!
# Quadratic estimates under finite averages

Work with upper bounds on the root mean square so tensorization
needs no choice of square roots at zero.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {P : ProbDist E ℝ}
    {a b C : ℝ} {f g v : E → ℝ}

theorem expect_nonnegative (P : ProbDist E ℝ) (e : ∀ x, 0 ≤ f x) : 0 ≤ P.expect f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (e x)

theorem expect_cs (P : ProbDist E ℝ) (h : ∀ x, 0 ≤ f x) (j : ∀ x, 0 ≤ g x)
    (l : ∀ x, v x ^ 2 ≤ f x * g x) : P.expect v ^ 2 ≤ P.expect f * P.expect g := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => mul_nonneg (P.nonneg x) (h x)) (fun x _ => mul_nonneg (P.nonneg x) (j x))
    fun x _ => ?_
  rw [mul_pow,mul_mul_mul_comm,sq (P x)]
  exact mul_le_mul_of_nonneg_left (l x) (mul_self_nonneg _)

structure RMS (P : ProbDist E ℝ) (f : E → ℝ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  sq : P.expect (fun x => f x ^ 2) ≤ a ^ 2

theorem RMS.mul_le (u : RMS P f a) (w : RMS P g b) :
    P.expect (fun x => f x * g x) ≤ a * b := by
  have c := expect_cs P (f := fun x => f x ^ 2) (g := fun x => g x ^ 2)
    (v := fun x => f x * g x) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun x => (mul_pow _ _ _).le)
  refine le_of_sq_le_sq ?_ (mul_nonneg u.nonneg w.nonneg)
  rw [mul_pow]
  exact c.trans (mul_le_mul u.sq w.sq (expect_nonnegative _ fun _ => sq_nonneg _) (sq_nonneg _))

theorem RMS.add (u : RMS P f a) (w : RMS P g b) : RMS P (fun x => f x + g x) (a+b) := by
  refine ⟨add_nonneg u.nonneg w.nonneg,?_⟩
  have h (x : E) : (f x + g x)^2 = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by ring
  simp only [h,ProbDist.expect_add,ProbDist.expect_const_mul]
  linarith only [u.sq,w.sq,u.mul_le w]

theorem RMS.scale (u : RMS P f a) (h : 0 ≤ b) : RMS P (fun x => b * f x) (b * a) := by
  refine ⟨mul_nonneg h u.nonneg,?_⟩
  simp only [mul_pow,ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left u.sq (sq_nonneg _)

theorem RMS.sum {I : Type} {w : I → E → ℝ} {x : I → ℝ}
    (s : Finset I) (h : ∀ i, RMS P (w i) (x i)) :
    RMS P (fun a => ∑ i ∈ s, w i a) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨le_rfl,by rw [ProbDist.expect_const]⟩
  | insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (h i).add ih

theorem RMS.average {w : F → E → ℝ} {x : F → ℝ}
    (q : ProbDist F ℝ) (h : ∀ i, RMS P (w i) (x i)) :
    RMS P (fun a => q.expect (fun i => w i a)) (q.expect x) :=
  RMS.sum Finset.univ fun i => (h i).scale (q.nonneg i)

theorem swap_means (p : ProbDist E ℝ) (q : ProbDist F ℝ) (u : E → F → ℝ) :
    p.expect (fun x => q.expect (u x)) = q.expect (fun y => p.expect (fun x => u x y)) := by
  simp only [ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

end Rati.Condensation.Law.Marginal
