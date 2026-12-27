/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ForecastCut
import Rati.Condensation.MomentVariation

/-!
# Detecting a posterior shift with one binary question

A bit recording which side of a nearby threshold the posterior
lies on detects its change. Any record that predicts this bit
accurately has to move the posterior as well.
-/

noncomputable section
namespace Rati.Condensation.Law.Forecast
open Real Set Function Rati.Learning

variable {F E S T B : Type} [Fintype F] {ν : Law F} {ε η τ : ℝ} {n : ℕ}

open Local

open Classical in
theorem payoff (z : F → E) (s : F → S) (a : E) {g : F → ℝ} (h : FactorsThrough g s) :
    ν.p.expect (fun w => g w * ν.posterior z s (s w) a) =
      ν.p.expect (fun w => if z w = a then g w else 0) := by
  simp only [ProbDist.expect,mul_left_comm _ (g _),← ν.flow_match,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← ν.flow_sum s y,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [ν.flow_symm s x y]
  by_cases e : s x = s y
  · rw [h e]
    split <;> ring
  simp [flow,e]

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_bound (b : Bool) (y : ℝ) : sign b * y ≤ |y| := by
  cases b
  · simpa [sign] using neg_le_abs y
  simpa [sign] using le_abs_self y

theorem test_shift {r : ℝ} (p : 0 ≤ r) (h : r ≤ ε) (y : ℝ) :
    |y| ≤ sign (above r y) * y + 2*ε := by
  by_cases c : r ≤ y
  · simp only [sign,above,c,decide_true,ite_true,one_mul]
    rw [abs_le]
    constructor <;> linarith
  simp only [sign,above,c,decide_false,Bool.false_eq_true,ite_false,neg_one_mul]
  rw [abs_le]
  constructor <;> linarith

theorem witness [Finite E] (z : F → E) (s : F → S) (t : F → T) (u : F → B) (a : E)
    (p : FactorsThrough s t) {r : ℝ} (h : r ∈ Icc (0 : ℝ) ε)
    {b : F → Bool} (k : b = fun v =>
      above r (ν.posterior z t (t v) a - ν.posterior z s (s v) a))
    (e : 0 < ε) (c : ν.given b (fun w => (u w, s w)) ≤ ε ^ 2) :
    ν.p.expect (fun v => |ν.posterior z t (t v) a - ν.posterior z s (s v) a|) ≤
      ν.p.expect (fun v => |ν.posterior z (fun w => (u w,s w)) (u v,s v) a -
        ν.posterior z s (s v) a|) + 3*ε := by
  let j := fun w => (u w,s w)
  let l := fun w => (b w,j w)
  let f := fun w => sign (b w)
  let d := fun w => ν.posterior z l (l w) a - ν.posterior z j (j w) a
  have m : FactorsThrough f t := by
    intro v w eq
    simp only [f,k,eq,p eq]
  have n : FactorsThrough f l := fun _ _ g => congrArg sign (congrArg Prod.fst g)
  have cost : ν.given z j - ν.given z l ≤ ε^2 := by
    linarith only [ν.given_chain_pair z b j,c,ν.given_nonneg b (fun w => (z w,j w))]
  have d1 : ν.p.expect (fun v => 2 * d v ^ 2) ≤ ε^2 :=
    (Relative.change_sq (t := l) (s := j) (fun _ _ eq => congrArg Prod.snd eq) ν z a).trans cost
  have d2 : ν.p.expect (fun v => |d v|) ≤ ε := by
    have q (v) : 2*ε * |d v| ≤ 2*d v^2 + ε^2 := by
      linarith only [sq_nonneg (ε - |d v|),sq_abs (d v),sq_nonneg (d v)]
    have o := ν.p.expect_mono q
    rw [ProbDist.expect_const_mul,ProbDist.expect_add,ProbDist.expect_const] at o
    apply le_of_mul_le_mul_left _ e
    linarith only [o,d1]
  have g := ν.p.expect_mono fun v => test_shift h.1 h.2
    (ν.posterior z t (t v) a - ν.posterior z s (s v) a)
  simp only [← show ∀ v, b v = _ from congrFun k] at g
  simp only [mul_sub,ProbDist.expect_add,ProbDist.expect_sub,ProbDist.expect_const] at g
  have w (v) : f v * ν.posterior z l (l v) a - f v * ν.posterior z s (s v) a ≤
      |ν.posterior z j (j v) a - ν.posterior z s (s v) a| + |d v| := by
    unfold f d
    linarith only [sign_bound (b v) (ν.posterior z l (l v) a - ν.posterior z j (j v) a),
      sign_bound (b v) (ν.posterior z j (j v) a - ν.posterior z s (s v) a)]
  have o := ν.p.expect_mono w
  rw [ProbDist.expect_sub,ProbDist.expect_add] at o
  rw [← (payoff (ν := ν) z t a m).trans (payoff z l a n).symm] at o
  linarith only [g,o,d2]

end Rati.Condensation.Law.Forecast
