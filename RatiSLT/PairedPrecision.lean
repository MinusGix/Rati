/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PairedScales
import RatiSLT.TwoScaleBounds

/-! # Mean precision in the two matched designs

The separated scales attain the inverse square root rate in
the full quadratic budget at block ends. The nearby scales
can be arbitrarily far above this scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}
variable {a b : ℕ → ℝ}
variable {L : ℕ → ℝ}

theorem PairedPlan.past (h : PairedPlan L N D) (n : ℕ) :
    signBudget (pairCounts N) (twoScales D) (2 * n) ≤ 5 * census N n := by
  induction n with
  | zero => simp [signBudget, census]
  | succ n ih =>
    rw [two_scales_budget, census_succ, Nat.cast_add]
    have he : D n ^ 2 ≤ 1 := pow_le_one₀ (h.positive n).le (by linarith only [h.small n])
    linarith only [ih, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (N n))]

theorem PairedPlan.previous_scale (h : PairedPlan L N D) (n : ℕ) :
    (1 + 10 * census N n) * D n ^ 8 ≤ 1 := by
  have hh : 0 ≤ 10 * (census N n : ℝ) := by positivity
  have hp := h.positive n
  have ht : D n ^ 4 ≤ noiseScale (10 * census N n) := by
    have hu : D n ^ 4 ≤ D n ^ 2 := pow_le_pow_of_le_one hp.le
      (by linarith only [h.small n]) (by decide)
    exact hu.trans (le_trans (le_mul_of_one_le_left (sq_nonneg _)
      (by linarith only [abs_nonneg (L n)])) (h.balance n).le)
  have hl := pow_le_pow_left₀ (pow_pos hp 4).le ht 2
  rw [← pow_mul, noiseScale_sq hh, ← one_div, le_div_iff₀ (by positivity)] at hl
  rw [mul_comm]
  exact hl

theorem PairedPlan.full_scale (h : PairedPlan L N D) (n : ℕ) :
    D n ^ 4 ≤ 4 * signScale (pairCounts N) (twoScales D) (2 * (n + 1)) := by
  let B := signBudget (pairCounts N) (twoScales D) (2 * (n + 1))
  have hb : 0 ≤ B := signBudget_nonneg _ _ _
  have he : (1 + B) * D n ^ 8 ≤ 16 := by
    unfold B
    rw [two_scales_budget]
    have hp := (h.past n).trans (show (5 : ℝ) * census N n ≤ 10 * census N n
      by linarith only [Nat.cast_nonneg (α := ℝ) (census N n)])
    linarith only [h.previous_scale n, (h.counts n).2,
      mul_le_mul_of_nonneg_right hp (pow_pos (h.positive n) 8).le]
  change _ ≤ 4 * noiseScale B
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (noiseScale_pos hb).le)
  rw [mul_pow, noiseScale_sq hb, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [mul_comm, show (4 : ℕ) * 2 = 8 by norm_num, show (4 : ℝ) ^ 2 = 16 by norm_num]
  exact he

theorem PairedPlan.mean_gap (h : PairedPlan L N D) (n : ℕ) :
    64 * (|L n| + 1) * (7 * D n ^ 4) <
      (oneSign (pairCounts N) (closeScales N D)).modulus (2 * (n + 1)) (moment 1) := by
  refine lt_of_lt_of_le ?_ (close_scale_ambiguity (h.positive n) (h.small n) (h.people n))
  linarith only [mul_lt_mul_of_pos_right (h.balance n) (pow_pos (h.positive n) 2)]

end Rati.SLT.DiscountProbe.FreshPanel
