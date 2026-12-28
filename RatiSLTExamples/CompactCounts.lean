/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CompactSpeed

/-!
# Uniform prediction of the two integer summaries

The expected unrounded counts depend continuously on the compactified
parameters. After dividing by the same slope as in the signal fit,
the observed integer counts have uniformly vanishing squared error.
This calculation works for arbitrary logits.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.CompactSpeed

open Rati.Learning BinaryRegression Contrast BinaryEvidence Filter Set MeasureTheory
open scoped Topology

def statistic (n : ℕ) (a : Row n) (j : Bool) := (encode n a j : ℝ) / slope n

def predicted (n : ℕ) (w : ℝ × ℝ) (j : Bool) :=
  drift (fun i : Fin n => logits w i) (weights n j) / slope n

def countBound (n : ℕ) := 144 / curvature ^ 2 / logSize n

theorem continuous_predicted (n : ℕ) : Continuous (predicted n) := by
  refine continuous_pi fun j => ?_
  have hh (i : Fin n) := continuous_logits i.val
  unfold predicted drift
  refine (continuous_finsetSum _ fun i _ => continuous_const.mul ?_).div_const _
  change Continuous (fun w => Real.tanh (logits w i))
  simp only [Real.tanh_eq_sinh_div_cosh]
  exact (Real.continuous_sinh.comp (hh i)).div (Real.continuous_cosh.comp (hh i))
    (fun _ => (Real.cosh_pos _).ne')

theorem countBound_zero : Tendsto countBound atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop logSize_atTop

variable {n : ℕ} {w : ℝ × ℝ} {ε : ℝ}

theorem weight_ratio (hl : 4 ≤ logSize n) :
    2 * ((∑ j, strength (weights n j)) + 2) / slope n ^ 2 ≤ countBound n := by
  have hs : (∑ j, strength (weights n j)) ≤ 1 + logSize n :=
    (total_strength n).trans (harmonic_upper n)
  have hp : 0 < logSize n := by linarith
  have hc := curvature_pos
  unfold slope countBound
  field_simp
  linarith only [hs, hl]

theorem squared_distance (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (w : ℝ × ℝ) (a : Row n) :
    dist (statistic n a) (predicted n w) ^ 2 ≤
      2 * ((∑ j, projection (fun i : Fin n => logits w i) (weights n j) a ^ 2) + 2) /
        slope n ^ 2 := by
  let u := fun i : Fin n => logits w i
  let b := fun j => (encode n a j : ℝ)
  have hp := slope_pos hl
  have he : dist (statistic n a) (predicted n w) ≤ residual (weights n) u b / slope n := by
    refine (dist_pi_le_iff (div_nonneg (Real.sqrt_nonneg _) hp.le)).mpr fun j => ?_
    rw [Real.dist_eq, statistic, predicted, ← sub_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (residual_ge _ u b j) hp.le
  refine (pow_le_pow_left₀ dist_nonneg he 2).trans ?_
  rw [div_pow]
  have hh := residual_approx_sq u a (d := weights n) (b := b) (encode_bound hn a)
  rw [Fintype.card_bool, Nat.cast_ofNat] at hh
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

theorem count_risk (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (w : ℝ × ℝ) :
    (truth (logits w) n).expect (fun a => dist (statistic n a) (predicted n w) ^ 2)
      ≤ countBound n := by
  refine ((truth (logits w) n).expect_mono (squared_distance hn hl w)).trans ?_
  simp_rw [div_eq_mul_inv]
  rw [ProbDist.expect_mul_const, ProbDist.expect_const_mul, ProbDist.expect_add,
    ProbDist.expect_const, ProbDist.expect_sum _ (fun j a =>
      projection (fun i : Fin n => logits w i) (weights n j) a ^ 2), ← div_eq_mul_inv]
  refine le_trans ?_ (weight_ratio hl)
  gcongr 2 * (?_ + _) / _
  exact Finset.sum_le_sum fun _ _ => projection_moment_le _ _

theorem count_chance (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hε : 0 < ε) (w : ℝ × ℝ) :
    (law w).real {s | ε < dist (statistic n (ProbDist.samplePrefix n s)) (predicted n w)} ≤
      countBound n / ε ^ 2 := by
  let S := {a | ε < dist (statistic n a) (predicted n w)}
  change (streamLaw (logits w)).real (ProbDist.samplePrefix n ⁻¹' S) ≤ _
  rw [stream_chance, le_div_iff₀' (by positivity), ProbDist.chance,
    ← ProbDist.expect_const_mul]
  refine le_trans ((truth (logits w) n).expect_mono ?_) (count_risk hn hl w)
  intro a
  split_ifs with h
  · rw [mul_one]
    exact pow_le_pow_left₀ hε.le (le_of_lt h) 2
  rw [mul_zero]
  exact sq_nonneg _

theorem accurate (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ w ∈ space,
      (law w).real {s | ε < dist (statistic n (ProbDist.samplePrefix n s)) (predicted n w)}
        ≤ η := by
  filter_upwards [eventually_ge_atTop 1, logSize_atTop.eventually (eventually_ge_atTop 4),
    countBound_zero.eventually (gt_mem_nhds (mul_pos hη (sq_pos_of_pos hε)))] with n hn hl he w _
  exact (count_chance hn hl hε w).trans ((div_le_iff₀ (by positivity)).mpr he.le)

end Rati.SLT.DiscountProbe.Ages.CompactSpeed
