/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreShift

/-! # Coupling an observed test to a reference threshold

The slope can vanish. Keeping it on the left makes the bound
usable for comparing two populations as they approach each other.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

def evidenceTest (g : A → ℝ) (y : A) := decide (g y ≤ 0)

theorem evidenceTest_miss (q : ProbDist A ℝ) (g : A → ℝ) :
    miss q (evidenceTest g) = q.expect (fun y => scoreStep (g y) 0) := by
  unfold miss
  refine congrArg q.expect (funext fun y => ?_)
  simp only [scoreStep, evidenceTest, decide_eq_true_eq, add_zero]
  split_ifs <;> linarith

theorem step_difference (ha : 0 ≤ a) (hd : 0 < d) (x t y : ℝ) :
    a * d * |scoreStep y 0 - scoreStep x t| ≤
      a * d * (scoreStep x (t + d) - scoreStep x (t - d)) + |y - a * (x + t)| := by
  have hn := mul_nonneg ha hd.le
  have hh := mul_le_mul_of_nonneg_left (scoreStep_mono x
    (show t - d ≤ t + d by linarith)) hn
  by_cases he : scoreStep y 0 = scoreStep x t
  · rw [he, sub_self, abs_zero, mul_zero, mul_sub]
    exact add_nonneg (sub_nonneg.mpr hh) (abs_nonneg _)
  unfold scoreStep at he ⊢
  simp only [add_zero] at he ⊢
  split_ifs at he ⊢ <;> norm_num at * <;>
    nlinarith [le_abs_self (y - a * (x + t)), neg_le_abs (y - a * (x + t))]

theorem coupled_test (c : ProbDist.Coupling p q) (ha : 0 ≤ a) (hd : 0 < d)
    (he : c.law.expect (fun y => |g y.2 - a * (X y.1 + t)|) ≤ e) :
    a * |miss q (evidenceTest g) - scoreCDF p X t| ≤ a * stepBand p X d t + e / d := by
  have hh := c.law.expect_mono fun y => step_difference ha hd (X y.1) t (g y.2)
  rw [ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_const_mul,
    ProbDist.expect_sub, c.left (fun y => scoreStep (X y) (t + d)),
    c.left (fun y => scoreStep (X y) (t - d))] at hh
  have hj := c.law.abs_expect_le
    (fun y => scoreStep (g y.2) 0 - scoreStep (X y.1) t)
  rw [ProbDist.expect_sub, c.right (fun y => scoreStep (g y) 0),
    c.left (fun y => scoreStep (X y) t)] at hj
  rw [evidenceTest_miss, stepBand, scoreCDF, scoreCDF, scoreCDF, ← sub_le_iff_le_add',
    le_div_iff₀ hd]
  linarith only [hh, he, mul_le_mul_of_nonneg_left hj (mul_nonneg ha hd.le)]

end Rati.SLT.Switch
