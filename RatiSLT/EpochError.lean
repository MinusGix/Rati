/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeMixture
import RatiSLT.ProbeBlock
import RatiSLT.ProbePowers
import Rati.Learning.LogEpoch

/-! # Uniform likelihood errors on a log-clock epoch

Only the inner part of the shift range is used for the converse.
All shifts are small enough to forget the entry score. At exit
even the smallest shift is far outside the likelihood peak.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}
open LogEpoch
variable {d x : ℝ} {Z : ℕ → ℝ}

namespace Epoch

def lo (d : ℝ) := Real.exp (-9 * d)
def hi (d : ℝ) := Real.exp (-6 * d)

theorem lo_pos (d : ℝ) : 0 < lo d := Real.exp_pos _

theorem lo_lt (hd : 0 < d) : lo d < hi d :=
  Real.exp_lt_exp.mpr (by linarith only [hd])

theorem span (d : ℝ) : Real.log (hi d) - Real.log (lo d) = 3 * d := by
  rw [hi, lo, Real.log_exp, Real.log_exp]
  ring

variable {t₀ x₀ : ℝ}

private theorem entry_clock (hd : 1 ≤ d) (hu : u ∈ Icc (lo d) (hi d))
    (ht₀ : t₀ ≤ Real.exp (10 * d) + 1) :
    t₀ * u ^ 2 ≤ 2 * Real.exp (-(2 * d)) := by
  have he : t₀ ≤ 2 * Real.exp (10 * d) := by
    linarith only [ht₀, Real.one_le_exp (by linarith only [hd] : 0 ≤ 10 * d)]
  refine (mul_le_mul he (pow_le_pow_left₀ ((lo_pos d).le.trans hu.1) hu.2 2)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_assoc, hi, sq, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem quartic (hd : 1 ≤ d) (hu : u ∈ Icc (lo d) (hi d))
    (ht : t ≤ Real.exp (20 * d) + 1) : t * u ^ 4 ≤ 2 := by
  have he : t ≤ 2 * Real.exp (20 * d) := by
    linarith only [ht, Real.one_le_exp (by linarith only [hd] : 0 ≤ 20 * d)]
  refine (mul_le_mul he (pow_le_pow_left₀ ((lo_pos d).le.trans hu.1) hu.2 4)
    (by positivity) (by positivity)).trans ?_
  rw [mul_assoc, hi, ← Real.exp_nat_mul, ← Real.exp_add]
  apply mul_le_of_le_one_right zero_le_two
  rw [Real.exp_le_one_iff]
  norm_num
  linarith only [hd]

private theorem entry_score (hd : 1 ≤ d) (hu : u ∈ Icc (lo d) (hi d))
    (ht₀ : t₀ ≤ Real.exp (10 * d) + 1) (hx₀ : x₀ ^ 2 ≤ 120 * d * t₀) :
    -16 ≤ x₀ * u := by
  have hp := zero_lt_one.trans_le hd
  have he : 2 * d * Real.exp (-(2 * d)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (2 * d)]
  have hh : (x₀ * u) ^ 2 ≤ 120 := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hx₀ (sq_nonneg u),
      mul_le_mul_of_nonneg_left (entry_clock hd hu ht₀) hp.le, he]
  nlinarith only [hh, sq_nonneg (x₀ * u + 16)]

/-- Deterministic error budget for every prefix, in the original
clock and score coordinates. -/
theorem error_bound (hd : 1 ≤ d) (hu : u ∈ Icc (lo d) (hi d))
    (ht₀ : t₀ ≤ Real.exp (10 * d) + 1) (hp₀ : 0 ≤ t₀)
    (hx₀ : x₀ ^ 2 ≤ 120 * d * t₀) (ht : t ≤ Real.exp (20 * d) + 1) :
    -x₀ * u + t₀ * u ^ 2 / 2 + u ^ 2 * ((t - t₀) * u ^ 2 / 2) ≤ 20 := by
  have he := (entry_clock hd hu ht₀).trans
    (mul_le_of_le_one_right zero_le_two (Real.exp_le_one_iff.mpr (by linarith only [hd])))
  linarith only [entry_score hd hu ht₀ hx₀, he, quartic hd hu ht,
    mul_nonneg hp₀ (show 0 ≤ u ^ 4 by positivity)]

theorem ratio_bound (h : H.Bounded) (hd : 1 ≤ d) (hu : u ∈ Icc (lo d) (hi d))
    (ht₀ : t₀ ≤ Real.exp (10 * d) + 1) (hp₀ : 0 ≤ t₀)
    (hx₀ : x₀ ^ 2 ≤ 120 * d * t₀) (ht : t ≤ Real.exp (20 * d) + 1)
    {a : Row n} (hi : H.info n a = t - t₀) (hs : H.residual 0 n a = x - x₀) :
    H.ratio u n a ≤ Real.exp (x * u - t * u ^ 2 / 2 + 20) := by
  have he := (abs_le.mp (divergence_zero_error (h.probes_le a) u)).2
  change H.info n a * u ^ 2 / 2 - _ ≤ u ^ 2 * (H.info n a * u ^ 2 / 2) at he
  rw [hi] at he
  rw [ratio, law_apply, law_apply, likelihood_ratio, Real.exp_le_exp, sub_zero]
  change H.residual 0 n a * u - _ ≤ _
  rw [hs]
  linarith only [he, error_bound hd hu ht₀ hp₀ hx₀ ht]

theorem terminal_bound (hd : 4096 ≤ d) (hu : u ∈ Icc (lo d) (hi d))
    (ht : Real.exp (20 * d) ≤ t) (hx : x ^ 2 ≤ 120 * d * t) :
    Real.exp (x * u - t * u ^ 2 / 2 + 20) ≤ 1 / 2 := by
  have hd' : 0 ≤ d := by linarith only [hd]
  have he : 4096 * d ≤ t * u ^ 2 := by
    calc
      _ ≤ d ^ 2 := by linarith only [mul_le_mul_of_nonneg_right hd hd']
      _ ≤ Real.exp d ^ 2 := pow_le_pow_left₀ hd'
        (by linarith only [Real.add_one_le_exp d]) _
      _ = Real.exp (20 * d) * lo d ^ 2 := by
        rw [sq, lo, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul ht (pow_le_pow_left₀ (lo_pos d).le hu.1 2)
        (sq_nonneg _) ((Real.exp_pos _).le.trans ht)
  have hs : x * u ≤ t * u ^ 2 / 4 := by
    have hp := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4096) hd').trans he
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg u),
      mul_le_mul_of_nonneg_right he hp, mul_nonneg hd' hp]
  refine (Real.exp_le_exp.mpr (by linarith only [hd, he, hs] :
    x * u - t * u ^ 2 / 2 + 20 ≤ -1)).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le zero_lt_two (by linarith only [Real.add_one_le_exp 1])

end Epoch

end Rati.SLT.DiscountProbe.ProbePlan
