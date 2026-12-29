/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MeanReward
import RatiSLTExamples.RewardValue

/-! # A two-reward population needs only one action per person

The amplitude is shared and known. The score range explicitly
accounts for the loss of precision when the two action laws are close.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel ProbabilityTheory
open scoped ENNReal Topology

variable {K : Set (ℝ × ℝ)} {α : ℝ} {n N : ℕ → ℕ}
open LawFamily

def yesRate (x y : ℝ) := choice (x * y / (1 + y)) true

def yesScore (a : Row 1) : ℝ :=
  if a = follow (fun _ : Fin 0 => false) true then 1 else 0

theorem yesScore_mean (α : ℝ) (w : K) :
    (((restricted α K).rows 1).law w).expect yesScore = yesRate w.val.1 w.val.2 := by
  have hh := firstYes_mean α w.val
  rw [firstYes, signal_hit] at hh
  simp only [ProbDist.expect, yesScore, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact hh

variable {x z y : ℝ}

theorem yesRate_lt (hx : x < z) (hy : 0 < y) : yesRate x y < yesRate z y :=
  increasing_choice (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hx hy) (by positivity))

def spread (x z y : ℝ) := (z - x) / (yesRate z y - yesRate x y)

theorem spread_pos (hx : x < z) (hy : 0 < y) : 0 < spread x z y :=
  div_pos (sub_pos.mpr hx) (sub_pos.mpr (yesRate_lt hx hy))

/-- An unbiased table. Individual scores may lie outside the
reward interval. -/
def calibrated (x z y : ℝ) (a : Row 1) :=
  x + spread x z y * (yesScore a - yesRate x y)

theorem calibrated_mean (α : ℝ) (hx : x < z) (hy : 0 < y) (w : K)
    (hw : w.val = (x, y) ∨ w.val = (z, y)) :
    (((restricted α K).rows 1).law w).expect (calibrated x z y) = rewardOn K w := by
  unfold calibrated rewardOn
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul, ProbDist.expect_sub,
    ProbDist.expect_const, yesScore_mean]
  rcases hw with h | h
  · simp [h]
  rw [h]
  change x + spread x z y * (yesRate z y - yesRate x y) = z
  rw [spread, div_mul_cancel₀ _ (sub_pos.mpr (yesRate_lt hx hy)).ne']
  ring

theorem calibrated_range (hx : x < z) (hy : 0 < y) (a : Row 1) :
    calibrated x z y a ∈ Icc (x - spread x z y * yesRate x y)
      (x - spread x z y * yesRate x y + spread x z y) := by
  have hh := spread_pos hx hy
  unfold calibrated yesScore
  split <;> constructor <;> linarith

/-- The probability of an error of size ε decays exponentially,
uniformly over the unknown proportion of high rewards. -/
theorem two_rewards [CompactSpace K] (α : ℝ) (hx : x < z) (hy : 0 < y)
    (hK : ∀ w : K, w.val = (x, y) ∨ w.val = (z, y)) (μ : ProbabilityMeasure K)
    (m : ℕ) [NeZero m] {ε : ℝ} (hε : 0 ≤ ε) :
    (((restricted α K).panel.law 1 μ).iid m).chance (fun w =>
      ε ≤ |scoreMean (calibrated x z y) w - populationMean (rewardOn K) μ|) ≤
      2 * Real.exp (-2 * m * (ε / spread x z y) ^ 2) := by
  have hg : Continuous (rewardOn K) := continuous_fst.comp continuous_subtype_val
  have hb (w : K) : |(((restricted α K).rows 1).law w).expect
      (calibrated x z y) - rewardOn K w| ≤ 0 := by
    rw [calibrated_mean α hx hy w (hK w), sub_self, abs_zero]
  simpa only [sub_zero, scoreMean, panel] using score_confidence μ m
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _)) hb
    (spread_pos hx hy) (calibrated_range hx hy) hε

end Rati.SLT.DiscountProbe.Saturating
