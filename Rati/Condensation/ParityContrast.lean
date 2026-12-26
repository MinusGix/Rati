/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySample

/-!
# Localizing the error of an empirical covariance comparison

The difference of two empirical covariances includes products of
averages. On a good event for just two of the averages we bound that
difference by the mean of one fixed contrast. Its second moment scales
with the number of incorrect bits.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
  {a : E → Bool × Bool} {N : ℕ} [NeZero N]

def wrong (b a : E → Bool × Bool) (i : Bool) (w : E) :=
  miss (Words.read i (b w)) (Words.read i (a w))

def count (b a : E → Bool × Bool) (w : E) :=
  wrong b a false w + wrong b a true w

theorem expected_count (μ : Law E) (b a : E → Bool × Bool) :
    μ.p.expect (count b a) = errors μ b a := by
  unfold count
  rw [ProbDist.expect_add]
  rfl

omit [Fintype E] in
theorem count_bounds (b a : E → Bool × Bool) (w : E) :
    count b a w ∈ Icc (0 : ℝ) 2 ∧ (b w ≠ a w → 1 ≤ count b a w) := by
  simp only [count,wrong,Words.read,miss,ite_true,Bool.false_eq_true,ite_false,mem_Icc]
  split_ifs <;> norm_num; grind [Prod.ext]

theorem errors_pos (μ : Law E) (b a : E → Bool × Bool) :
    0 ≤ errors μ b a := by
  rw [← expected_count,← μ.p.expect_const 0]
  exact μ.p.expect_mono fun v => (count_bounds b a v).1.1

omit [Fintype E] in
/-- A single-observation bound on the contribution of a centering error. -/
theorem drift (b a : E → Bool × Bool) (i : Bool) (w : E) {t ρ : ℝ} (ht : |t| ≤ ρ / 8) :
    (test a i w - test b i w) * t ≤ ρ / 4 * wrong b a i w := by
  have h := abs_le.mp ht
  simp only [test,wrong]
  cases Words.read i (b w) <;> cases Words.read i (a w) <;>
    norm_num [miss,NoisyParity.sign] <;> linarith only [h.1,h.2]

def contrast (b a : E → Bool × Bool) (m ρ : ℝ) (w : E) :=
  jointSign a w - jointSign b w - (test a false w - test b false w) * m + ρ / 4 * count b a w

theorem compare (P : ProbDist E ℝ) {m ρ : ℝ}
    (right : |P.expect (test a true) - m| ≤ ρ / 8) (left : |P.expect (test b false)| ≤ ρ / 8) :
    cov P a - cov P b ≤ P.expect (contrast b a m ρ) := by
  rw [abs_sub_comm] at right
  have h := P.expect_mono fun w => add_le_add (drift b a false w right)
    (drift b a true w (show |-P.expect (test b false)| ≤ ρ / 8 by rwa [abs_neg]))
  simp only [ProbDist.expect_add,ProbDist.expect_mul_const,ProbDist.expect_const_mul,
    ProbDist.expect_sub] at h
  unfold contrast count
  simp only [cov,ProbDist.expect_add,ProbDist.expect_sub,
    ProbDist.expect_mul_const,ProbDist.expect_const_mul]
  linarith only [h]

theorem contrast_mean (e : Experiment n μ x b) (a : E → Bool × Bool) (ρ : ℝ)
    (h : ρ * errors μ b a ≤ cov μ.p b - cov μ.p a) :
    μ.p.expect (contrast b a (μ.p.expect (test a true)) ρ) ≤ -(3/4)*ρ * errors μ b a := by
  unfold cov at h
  unfold contrast
  simp only [ProbDist.expect_add,ProbDist.expect_sub,
    ProbDist.expect_mul_const,ProbDist.expect_const_mul,expected_count,balanced e] at *
  linarith only [h]

omit [Fintype E] in
theorem contrast_unit {m ρ : ℝ} (hm : |m| ≤ 1) (hr : ρ ∈ Icc (0 : ℝ) 1)
    (b a : E → Bool × Bool) (w : E) :
    |contrast b a m ρ w| ≤ 5 := by
  have side : |test a false w - test b false w| ≤ 2 := by
    apply (abs_sub _ _).trans
    norm_num [unit]
  have both : |jointSign a w - jointSign b w| ≤ 2 := by
    apply (abs_sub _ _).trans
    norm_num [jointSign,abs_mul,unit]
  obtain ⟨lo,hi⟩ := (count_bounds b a w).1
  unfold contrast
  refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg lo,abs_of_nonneg (div_nonneg hr.1 (by norm_num))]
  linarith only [both,mul_le_mul side hm (abs_nonneg _) (by norm_num),
    mul_le_mul hr.2 hi lo (by norm_num)]

theorem contrast_second (μ : Law E) {m ρ : ℝ} (hm : |m| ≤ 1) (hr : ρ ∈ Icc (0 : ℝ) 1)
    (b a : E → Bool × Bool) :
    μ.p.expect (fun w => contrast b a m ρ w ^ 2) ≤ 25 * errors μ b a := by
  rw [← expected_count,← ProbDist.expect_const_mul]
  apply μ.p.expect_mono
  intro w
  by_cases eq : b w = a w
  · simp [contrast,jointSign,test,eq,count,wrong,miss]
  have h := pow_le_pow_left₀ (abs_nonneg _) (contrast_unit hm hr b a w) 2
  rw [sq_abs] at h
  linarith only [h,(count_bounds b a w).2 eq]

end Rati.Condensation.NoisyParity.Refined.Fit
