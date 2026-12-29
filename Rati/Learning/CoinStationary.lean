/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountShift
import Rati.Math.WeightedRolle

/-!
# A bias where the error is orthogonal to any chosen statistic

Perturb the observed frequencies by any two positive pseudocounts.
A given statistic is orthogonal to the estimation error somewhere
in the open unit interval. The bias can depend on the statistic.
-/

noncomputable section
namespace Rati.Learning.CoinRisk
open Set Real Filter Topology ProbDist CountSimulation

variable {n : ℕ} {a b : ℝ}

def cell (y : Bool) (x : ℝ) := if y then x else 1-x

def slope (y : Bool) : ℝ := if y then 1 else -1

def likelihood (w : Word n) (x : ℝ) := ∏ i, cell (w i) x

def gradient (w : Word n) (x : ℝ) :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, cell (w j) x) * slope (w i)

theorem cell_deriv (y : Bool) (x : ℝ) : HasDerivAt (cell y) (slope y) x := by
  cases y
  · exact (hasDerivAt_id' x).const_sub 1
  exact hasDerivAt_id' x

theorem likelihood_deriv (w : Word n) (x : ℝ) :
    HasDerivAt (likelihood w) (gradient w x) x :=
  HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun i _ => cell_deriv (w i) x)

theorem identity (w : Word n) (x : ℝ) :
    x*(1-x)*gradient w x = likelihood w x * (count w - n*x) := by
  have e (y : Bool) : x*(1-x)*slope y = cell y x * (hit y-x) := by
    cases y <;> simp [cell,slope,hit]
    ring
  have hc : count w - n*x = ∑ i, (hit (w i)-x) := by
    simp [count,Finset.sum_sub_distrib]
  rw [hc,gradient,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_left_comm,e,← mul_assoc,Finset.prod_erase_mul _ (fun j => cell (w j) x) hi]
  rfl

def smooth (a b : ℝ) (w : Word n) := (count w+a)/(n+a+b)

/-- For any real function of the entire observation sequence,
some interior coin makes its expected product with the error zero. -/
theorem orthogonal (g : Word n → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ Q : ProbDist Bool ℝ, Q true ∈ Ioo (0 : ℝ) 1 ∧
      (Q.iid n).expect (fun w => (smooth a b w-Q true) * g w) = 0 := by
  let f (x : ℝ) := ∑ w, likelihood w x * g w
  let z (x : ℝ) := ∑ w, gradient w x * g w
  have hd (x : ℝ) : HasDerivAt f (z x) x :=
    HasDerivAt.fun_sum (u:=Finset.univ) fun w _ => (likelihood_deriv w x).mul_const (g w)
  obtain ⟨x,hx,he⟩ := Rati.Math.weighted_rolle ha hb
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => hd x)
  let Q : ProbDist Bool ℝ := mix x hx.1.le hx.2.le (dirac false) (dirac true)
  have hv : Q true = x := by simp [Q]
  have hw (w : Word n) : Q.iid n w = likelihood w x := by
    rw [iid_apply,likelihood]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases w i <;> simp [Q,cell]
  refine ⟨Q,hv.symm ▸ hx,?_⟩
  rw [hv,expect]
  apply mul_left_cancel₀ (show (n:ℝ)+a+b ≠ 0 by positivity)
  rw [mul_zero,Finset.mul_sum]
  unfold f z at he
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib] at he
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) he
  rw [← mul_assoc _ (gradient w x),identity,hw,smooth]
  field_simp
  ring

end Rati.Learning.CoinRisk
