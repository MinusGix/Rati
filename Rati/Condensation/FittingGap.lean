/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingComparison
import Rati.Learning.IndependentFluctuation

/-!
# Disagreement forces an upward error of square-root order

A pair of distinct lower scores at the same law have the same
mean. Their difference fluctuates on the square-root scale.
The empirical price must keep up with both.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

variable {n : ℕ} [NeZero n]

def RootGap (f : ProbDist E ℝ → ℝ) (P : ProbDist E ℝ) : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ ∀ (n : ℕ) [NeZero n], c * √(n:ℝ) ≤ bias f P n + C

theorem conflict (h : ∀ Q, 0 ≤ f Q) (a : Contact f P l) (b : Contact f P g)
    (i : E) (p : 0 < P i) (d : l i ≠ g i) : RootGap f P := by
  let y := fun j => l j - g j
  have m : P.expect y = 0 := by simp only [y,expect_sub,a.1,b.1,sub_self]
  have v : 0 < P.expect (fun j => y j^2) :=
    (mul_pos p (sq_pos_of_ne_zero (sub_ne_zero.mpr d))).trans_le
      (Finset.single_le_sum (f := fun j => P j * y j^2)
        (fun j _ => mul_nonneg (P.nonneg j) (sq_nonneg _)) (Finset.mem_univ i))
  obtain ⟨c,e,k⟩ := P.absolute_sum_lower y m v
  obtain ⟨A,u⟩ := a.sample h
  obtain ⟨B,w⟩ := b.sample h
  refine ⟨c/2,(A+B)/2,half_pos e,fun n _ => ?_⟩
  have t (z : Sample E n) :
      |∑ j, y (z j)| ≤ |(∑ j, l (z j)) - n * f (Law.empirical z)| +
        |(∑ j, g (z j)) - n * f (Law.empirical z)| := by
    simp only [y,Finset.sum_sub_distrib]
    simpa only [abs_sub_comm (n * f (Law.empirical z))] using
      abs_sub_le (∑ j, l (z j)) (n * f (Law.empirical z)) (∑ j, g (z j))
  have r := (k n).trans ((P.iid n).expect_mono t)
  rw [expect_add] at r
  linarith only [r,u n,w n]

theorem disagrees (h : ∀ Q, 0 ≤ f Q) (a : ¬ Agrees f P) : RootGap f P := by
  unfold Agrees at a
  push Not at a
  obtain ⟨l,g,c,b,i,u,d⟩ := a
  exact conflict h c b i u d

end Rati.Condensation.TwoReader.Histogram.Fitting
