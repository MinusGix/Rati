/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RateTangent
import Rati.Learning.SampleVariance

/-!
# The mean cost of optimizing at the empirical law

The expected chi-squared discrepancy is exactly (d - 1) / n.
Together with the supporting quadratic this bounds the upward
bias in the rate by a source-dependent constant divided by n.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Relative

variable {E X : Type} [Fintype E] (μ : Law E) (n : ℕ) [NeZero n]

theorem empirical_unbiased (f : E → ℝ) :
    (μ.iid n).p.expect (fun w => (Law.empirical w).expect f) = μ.p.expect f := by
  simp_rw [Law.empirical_expect]
  exact μ.p.expect_sampleAverage f (NeZero.pos n)

theorem empirical_variance (f : E → ℝ) :
    n * (μ.iid n).p.expect (fun w => ((Law.empirical w).expect f - μ.p.expect f)^2) =
      μ.p.expect (fun a => f a ^ 2) - (μ.p.expect f)^2 := by
  simp_rw [Law.empirical_expect]
  have h := μ.p.variance_sampleAverage f (NeZero.pos n)
  exact (congrArg ((n:ℝ) * ·) h).trans (mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n))

theorem empirical_chi :
    n * (μ.iid n).p.expect (fun w => chi (Law.empirical w).prob μ.p.prob) =
      (Fintype.card E : ℝ) - 1 := by
  classical
  have one (a : E) :
      n * (μ.iid n).p.expect (fun w => (Law.empirical w a - μ.p a)^2 / μ.p a) =
        1 - μ.p a := by
    let f (b : E) := if b = a then (1:ℝ) else 0
    have eval (q : ProbDist E ℝ) : q.expect f = q a := by simp [ProbDist.expect,f,mul_ite]
    have sq : (fun b => f b ^ 2) = f := by funext b; simp [f,ite_pow]
    have v := empirical_variance μ n f
    simp only [sq,eval] at v
    simp_rw [div_eq_mul_inv]
    rw [expect_mul_const,← mul_assoc,v]
    have p := μ.pos a
    field_simp
  unfold chi
  rw [expect_sum _ (fun a w => (Law.empirical w a - μ.p a)^2 / μ.p a),Finset.mul_sum]
  simp only [one,Finset.sum_sub_distrib,μ.p.sum_eq_one,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]

/-- The constant works for all sample lengths, including samples
which omit any number of the source's letters. -/
theorem empirical_rate (x : Bool → E → X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
      (μ.iid n).p.expect (fun w => n * rate x (Law.empirical w)) ≤ n * singleRate μ x + C := by
  obtain ⟨l,c,h,e,b⟩ := rate_tangent μ x
  have v : (1:ℝ) ≤ Fintype.card E := by
    have := μ.nonempty
    exact_mod_cast (Fintype.card_pos (α:=E))
  refine ⟨c * (Fintype.card E - 1),mul_nonneg h (sub_nonneg.mpr v),fun m _ => ?_⟩
  have u := (μ.iid m).p.expect_mono (fun w => b (Law.empirical w))
  rw [expect_const_mul]
  refine (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ m)).trans_eq ?_
  rw [expect_add,empirical_unbiased,e,expect_const_mul,mul_add,mul_left_comm (m:ℝ) c,empirical_chi]

end Rati.Condensation.TwoReader.Histogram
