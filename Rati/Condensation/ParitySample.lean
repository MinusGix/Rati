/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEstimator
import Rati.Condensation.SampleTail

/-!
# Scores evaluated on independent draws of full reports

Only their two observed components enter the empirical covariance.
The population comparison below also uses the true labels.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
  {a : E → Bool × Bool} {N : ℕ} [NeZero N]

/-- Test the bit on one side with values in {-1,1}. -/
def test (a : E → Bool × Bool) (i : Bool) (w : E) :=
  NoisyParity.sign (Words.read i (a w))

omit [Fintype E] in
theorem unit (a : E → Bool × Bool) (i : Bool) (w : E) : |test a i w| = 1 := by
  unfold test NoisyParity.sign
  split <;> norm_num

def jointSign (a : E → Bool × Bool) (w : E) := test a false w * test a true w

def cov (P : ProbDist E ℝ) (a : E → Bool × Bool) :=
  P.expect (jointSign a) - P.expect (test a false) * P.expect (test a true)

theorem balanced (e : Experiment n μ x b) (i : Bool) : μ.p.expect (test b i) = 0 := by
  refine (e.push.expect (fun z => NoisyParity.sign (Words.read i z))).trans ?_
  cases i <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool,square,cell,Words.read,
    NoisyParity.sign]; ring

theorem flip_cov (P : ProbDist E ℝ) (a : E → Bool × Bool) (k : Bool) :
    cov P (orientBy k ∘ a) = cov P a := by
  let m : ℝ := if k then 1 else -1
  have sq : m ^ 2 = 1 := by cases k <;> norm_num [m]
  have step (i) : test (orientBy k ∘ a) i = fun w => m * test a i w := by
    funext w
    simp only [test,Function.comp_apply]
    generalize a w = v
    rcases v with ⟨(_|_),(_|_)⟩ <;> cases i <;> cases k <;>
      norm_num [orientBy,m,Words.read,NoisyParity.sign]
  have p : jointSign (orientBy k ∘ a) = jointSign a := by
    funext w
    simp only [jointSign,step]
    rw [mul_mul_mul_comm,← pow_two]
    simp [sq]
  rw [cov,cov,p,step,step,ProbDist.expect_const_mul,ProbDist.expect_const_mul,
    mul_mul_mul_comm,← pow_two,sq,one_mul]

section Tables
variable [Fintype X]

open Classical in
theorem population (μ : Law E) (x : Bool → E → X) (c : Rule X) :
    cov μ.p (applyRule c x) = score (observed μ x) c := by
  simp only [observed,score,ProbDist.expect_map]
  rfl

theorem measured (w : Fin N → E) (x : Bool → E → X) (c : Rule X) :
    cov (empirical w) (applyRule c x) = score (empirical (reports x ∘ w)) c := by
  classical
  rw [← empirical_map]
  simp only [score,ProbDist.expect_map]
  rfl

end Tables

theorem true_score (e : Experiment n μ x b) : cov μ.p b = 1 - 2 * n.p := by
  rw [cov,balanced e false,zero_mul,sub_zero]
  refine (e.push.expect (jointSign id)).trans ?_
  norm_num [jointSign,test,Fintype.sum_prod_type,Fintype.sum_bool,square,cell,Words.read,
    NoisyParity.sign]
  ring

theorem aligned [Finite X] (e : Experiment n μ x b) (c : Rule X) (k : Bool)
    (h : errors μ b (orientBy k ∘ applyRule c x) ≤ 2 * mismatch μ b (applyRule c x)) :
    (1 - 2 * n.p) * errors μ b (orientBy k ∘ applyRule c x) ≤
      cov μ.p b - cov μ.p (orientBy k ∘ applyRule c x) := by
  let := Fintype.ofFinite X
  rw [true_score e,flip_cov,population,score_eq e]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - 2 * n.p by linarith [n.small])]

end Rati.Condensation.NoisyParity.Refined.Fit
