/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LikelihoodGate

/-! # Transfer a decision error using its log likelihood

For any event, compare its probability between two laws.
Pay a likelihood factor up to the cutoff and use an explicit
variance budget above it.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Real Set LawFamily MeasureTheory

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {p q : ProbDist A ℝ} {w : ℝ}
variable {U σ : ℝ}

def miss (p : ProbDist A ℝ) (f : A → Bool) :=
  p.expect (fun y => if f y then 0 else 1)

theorem miss_nonneg (p : ProbDist A ℝ) (f : A → Bool) : 0 ≤ miss p f :=
  Finset.sum_nonneg fun y _ => mul_nonneg (p.nonneg _) (by dsimp only; split <;> norm_num)

theorem response_transfer (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    {g : A → ℝ} (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1) (hs : 0 < σ) (hu : klDiv q p + σ ≤ U) :
    q.expect g ≤ exp U * p.expect g +
      q.expect (fun y => (logRatio p q y - klDiv q p) ^ 2) / σ ^ 2 := by
  unfold ProbDist.expect
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hn := div_nonneg (mul_nonneg (hq y).le
    (sq_nonneg (logRatio p q y - klDiv q p))) (sq_nonneg σ)
  rcases le_total (logRatio p q y) U with h|h
  · have ht := exp_le_exp.mpr h
    rw [logRatio, exp_log (div_pos (hq y) (hp y))] at ht
    rw [← mul_assoc]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp y)).mp ht) (hg y).1) hn
  refine le_add_of_nonneg_of_le
    (mul_nonneg (exp_pos _).le (mul_nonneg (hp y).le (hg y).1)) ?_
  refine (mul_le_of_le_one_right (hq y).le (hg y).2).trans ?_
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (by linarith only [hu, h]) _)
    (hq y).le

theorem miss_transfer (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (f : A → Bool) (hs : 0 < σ) (hu : klDiv q p + σ ≤ U) :
    miss q f ≤ exp U * miss p f +
      q.expect (fun y => (logRatio p q y - klDiv q p) ^ 2) / σ ^ 2 := by
  exact response_transfer hp hq (g := fun y => if f y then 0 else 1)
    (fun _ => by split <;> norm_num) hs hu

theorem cutRisk_miss_zero (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (hw : 0 ≤ w) :
    cutRisk P f w 0 = w * miss (P 0) f := by
  rw [cutRisk, miss, ← ProbDist.expect_const_mul]
  refine congrArg (P 0).expect (funext fun y => ?_)
  cases f y <;> simp [cutLoss, hw, neg_nonpos.mpr hw]

theorem cutRisk_miss_right (P : unitInterval → ProbDist A ℝ) (f : A → Bool)
    (x : unitInterval) (hw : w ≤ x.val) :
    cutRisk P f w x = (x.val - w) * (1 - miss (P x) f) := by
  rw [cutRisk, miss, ← (P x).expect_const 1, ← ProbDist.expect_sub, ← ProbDist.expect_const_mul]
  refine congrArg (P x).expect (funext fun y => ?_)
  cases f y <;> simp [cutLoss, sub_nonneg.mpr hw, sub_nonpos.mpr hw]

end Rati.SLT.Switch
