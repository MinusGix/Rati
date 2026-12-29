/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingMean

/-!
# Empirical frequency estimates with missing letters

A sample of positive probability stays inside the face of its
source. Only the letters in that face contribute to the mean
chi-squared discrepancy.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

variable {n : ℕ} [NeZero n]

def bias (f : ProbDist E ℝ → ℝ) (P : ProbDist E ℝ) (n : ℕ) [NeZero n] :=
  (P.iid n).expect (fun z => n * f (Law.empirical z)) - n * f P

theorem supported (z : Sample E n) (h : 0 < P.iid n z) (i : E) (a : P i = 0) :
    Law.empirical z i = 0 := by
  classical
  have b (j) : z j ≠ i := by
    intro r
    have k : P.iid n z = 0 := by
      rw [ProbDist.iid_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [r,a])
    exact h.ne' k
  simp [Law.empirical,map_apply,b]

theorem empirical_mean (P : ProbDist E ℝ) (n : ℕ) [NeZero n] (g : E → ℝ) :
    (P.iid n).expect (fun z => (Law.empirical z).expect g) = P.expect g := by
  simp_rw [Law.empirical_expect]
  exact P.expect_sampleAverage g (NeZero.pos n)

theorem closed_chi (P : ProbDist E ℝ) (n : ℕ) [NeZero n] :
    n * (P.iid n).expect (fun z => chi (Law.empirical z).prob P.prob) ≤
      (Fintype.card E - 1 : ℝ) := by
  classical
  have one (a : E) :
      n * (P.iid n).expect (fun z => (Law.empirical z a - P a)^2 / P a) ≤ 1 - P a := by
    rcases (P.nonneg a).eq_or_lt with e|e
    · simp [← e]
    let g (b : E) := if b = a then (1:ℝ) else 0
    have eval (q : ProbDist E ℝ) : q.expect g = q a := by simp [expect,g,mul_ite]
    have sq : (fun b => g b ^ 2) = g := by funext b; simp [g,ite_pow]
    have v : n * (P.iid n).expect (fun z => ((Law.empirical z).expect g - P.expect g)^2) =
        P.expect (fun b => g b^2) - (P.expect g)^2 := by
      simp_rw [Law.empirical_expect]
      exact (congrArg ((n:ℝ) * ·) (P.variance_sampleAverage g (NeZero.pos n))).trans
        (mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n))
    simp only [sq,eval] at v
    simp_rw [div_eq_mul_inv]
    rw [expect_mul_const,← mul_assoc,v]
    exact le_of_eq (by field_simp)
  unfold chi
  rw [expect_sum _ (fun a z => (Law.empirical z a - P a)^2 / P a),Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => one a).trans_eq ?_
  rw [Finset.sum_sub_distrib,P.sum_eq_one,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]

end Rati.Condensation.TwoReader.Histogram.Fitting
