/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingSamples

/-!
# Using a local comparison on every possible sample

A comparison with the law of the sample may leave a small
neighborhood of the true probabilities. At such laws the
discrepancy already exceeds a strictly positive constant,
so increasing the coefficient suffices.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

variable {n : ℕ} [NeZero n]

theorem chi_zero_allowed (P Q : ProbDist E ℝ) : 0 ≤ chi Q.prob P.prob :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (P.nonneg i)

theorem Contact.extend (c : Contact f P l) (h : ∀ Q, 0 ≤ f Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Q : ProbDist E ℝ, (∀ i, P i = 0 → Q i = 0) →
      Q.expect l ≤ f Q + B * chi Q.prob P.prob := by
  obtain ⟨_,C,d,u⟩ := c
  let M := ∑ i, |l i|
  let A := ∑ i, (P i)⁻¹
  have m : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have k : 0 ≤ A := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (P.nonneg i)
  refine ⟨C + 4 * M * A,by positivity,fun Q e => ?_⟩
  have t := chi_zero_allowed P Q
  by_cases a : ∀ i, Q i ≤ 3 / 2 * P i
  · exact (u Q a).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) t))
  push Not at a
  obtain ⟨i,g⟩ := a
  have p : 0 < P i := (P.nonneg i).lt_of_ne fun z => by
    linarith only [z,e i z.symm,g]
  have j : P i / 4 ≤ chi Q.prob P.prob := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => (Q i - P i)^2 / P i)
      (fun j _ => div_nonneg (sq_nonneg _) (P.nonneg _)) (Finset.mem_univ i))
    rw [le_div_iff₀ p]
    nlinarith only [pow_le_pow_left₀ (half_pos p).le
      (show P i / 2 ≤ Q i - P i by linarith only [g]) 2]
  have w : (P i)⁻¹ ≤ A := Finset.single_le_sum (f := fun i => (P i)⁻¹)
    (fun i _ => inv_nonneg.mpr (P.nonneg i)) (Finset.mem_univ i)
  have z : 1 ≤ 4 * A * chi Q.prob P.prob := calc
    _ = 4 * (P i)⁻¹ * (P i/4) := by field_simp
    _ ≤ _ := by gcongr
  have l' : Q.expect l ≤ M := by
    rw [← Q.expect_const M]
    exact Q.expect_mono fun i => (le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |l i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  linarith only [l',h Q,mul_le_mul_of_nonneg_left z m,mul_nonneg d t]

theorem Contact.sample (c : Contact f P l) (h : ∀ Q, 0 ≤ f Q) :
    ∃ C : ℝ, ∀ (n : ℕ) [NeZero n],
      (P.iid n).expect (fun z => |(∑ i, l (z i)) - n * f (Law.empirical z)|) ≤
        bias f P n + C := by
  obtain ⟨B,d,k⟩ := c.extend h
  refine ⟨2 * (B * (Fintype.card E - 1)),fun n _ => ?_⟩
  let b (z : Sample E n) := n * chi (Law.empirical z).prob P.prob
  have t (z : Sample E n) (u : 0 < P.iid n z) :
      |(∑ i, l (z i)) - n * f (Law.empirical z)| ≤
        n * f (Law.empirical z) - n * (Law.empirical z).expect l + 2 * (B * b z) := by
    have m := mul_le_mul_of_nonneg_left (k _ (supported z u)) (Nat.cast_nonneg (α:=ℝ) n)
    have e : n * (Law.empirical z).expect l = ∑ i, l (z i) := by
      rw [Law.empirical_expect,mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne n)]
    have w := mul_nonneg d (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
      (chi_zero_allowed P (Law.empirical z)))
    unfold b
    rw [abs_le]
    constructor <;> linarith only [w,m,e]
  let y := (P.iid n).expect
    (fun z => n * f (Law.empirical z) - n * (Law.empirical z).expect l + 2 * (B * b z))
  refine le_trans (b := y) ?_ ?_
  · exact Finset.sum_le_sum fun z _ => by
      rcases ((P.iid n).nonneg z).eq_or_lt with a|a
      · rw [← a,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (t z a) a.le
  unfold y b
  simp only [bias,expect_add,expect_sub,expect_const_mul,empirical_mean,c.1]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (closed_chi P n) d) zero_le_two)

end Rati.Condensation.TwoReader.Histogram.Fitting
