/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedFit

/-!
# Minimax error for the speed of vanishing irrationality

The lower bound allows any full-record procedure, including randomized
finite reports. The matching decoder uses only the two integers. The
bounds are uniform over bands [a,b] in [0,1/2] and signal floors in (0,1/2].
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Set

variable {n : ℕ} {δ a b : ℝ} {w v : ℝ × ℝ}

def speedMse (n : ℕ) (est : (Fin n → Bool) → ℝ) (w : ℝ × ℝ) :=
  (experiment n w).expect fun y => (est y - w.2) ^ 2

def speedRule (hb : 0 ≤ b) (hab : a ≤ b) (hd : δ ≤ 1) (n : ℕ) (y : Fin n → Bool) :=
  (decode hab hd n (summarize hb n y)).2

def speedUpper := 8 * (1 + speedConst)

namespace Valid

variable (h : Valid b n)
include h

theorem speed_error (hδ : 0 < δ) (hw : w ∈ visible δ a b) (hv : v ∈ visible δ a b) :
    (v.2 - w.2) ^ 2 ≤ 8 * resolution δ a b n ^ 2 *
      (1 + speedGap n w v ^ 2 / speedNoise δ b n ^ 2) := by
  let r := speedGap n w v / speedNoise δ b n
  have hg := h.speedGap_nonneg w v
  have hq := h.speedNoise_pos hδ
  have hr : 0 ≤ r := div_nonneg hg hq.le
  have hl := log_scale hg hq
  rw [show 1 + speedGap n w v = Real.exp (Real.log n / 2 * |w.2 - v.2|) by
    unfold speedGap; ring, Real.log_exp] at hl
  have he : |w.2 - v.2| ≤ 2 * (1 + r) * resolution δ a b n := by
    rw [resolution, mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * (1 + r))]
    refine le_min ((visible_width hw hv).trans ?_) ?_
    · exact le_mul_of_one_le_left (sub_nonneg.mpr (hw.1.2.1.trans hw.1.2.2))
        (by linarith only [hr])
    · rw [← mul_div_assoc, le_div_iff₀ h.lp]
      unfold r
      linarith only [hl]
  rw [← neg_sq, neg_sub, ← sq_abs, ← div_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  change _ ≤ 8 * resolution δ a b n ^ 2 * (1 + r ^ 2)
  linarith only [mul_nonneg (sq_nonneg (1 - r)) (sq_nonneg (resolution δ a b n))]

theorem speed_upper (ha : 0 ≤ a) (hab : a ≤ b) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hw : w ∈ visible δ a b) :
    speedMse n (speedRule h.nonneg hab hd n) w ≤ speedUpper * resolution δ a b n ^ 2 := by
  have hq := h.speedNoise_pos hδ
  have hu := h.gap_risk ha hab hδ hd hw
  have he := (experiment n w).expect_mono fun y =>
    h.speed_error hδ hw (decode_mem hab hd (summarize h.nonneg n y))
  refine he.trans ?_
  rw [ProbDist.expect_const_mul, ProbDist.expect_add, ProbDist.expect_const]
  simp_rw [div_eq_mul_inv]
  rw [ProbDist.expect_mul_const]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right hu (by positivity)) _) (by positivity)).trans_eq ?_
  rw [mul_assoc speedConst, mul_inv_cancel₀ (by positivity), mul_one]
  unfold speedUpper
  ring

theorem speed_lower (hab : a ≤ b) (hδ : 0 < δ) (hd : δ ≤ 1 / 2)
    (est : (Fin n → Bool) → ℝ) :
    ∃ w ∈ visible δ a b, resolution δ a b n ^ 2 / 32768 ≤ speedMse n est w := by
  obtain ⟨w, hw, v, hv, hg, ht⟩ := h.speed_pair hab hδ hd
  have he : resolution δ a b n ^ 2 / 32768 ≤ max (speedMse n est w) (speedMse n est v) := by
    refine le_trans ?_ (two_point_square_loss (experiment n w) (experiment n v) w.2 v.2 est)
    rw [hg]
    unfold experiment
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (resolution δ a b n))]
  exact (le_max_iff.mp he).elim (fun ht => ⟨w, hw, ht⟩) (fun ht => ⟨v, hv, ht⟩)

theorem speed_randomized_lower (hab : a ≤ b) (hδ : 0 < δ) (hd : δ ≤ 1 / 2)
    {A : Type*} [Fintype A] (decoder : Channel (Fin n → Bool) A ℝ) (report : A → ℝ) :
    ∃ w ∈ visible δ a b, resolution δ a b n ^ 2 / 32768 ≤
      (experiment n w).expect fun y => (decoder y).expect fun j => (report j - w.2) ^ 2 := by
  obtain ⟨w, hw, v, hv, hg, ht⟩ := h.speed_pair hab hδ hd
  have hm := two_point_square_loss_rand (experiment n w) (experiment n v)
    w.2 v.2 decoder report
  have hl : resolution δ a b n ^ 2 / 32768 ≤ (w.2 - v.2) ^ 2 / 4 *
      (1 - tvDist (experiment n w) (experiment n v)) := by
    rw [hg]
    unfold experiment
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (resolution δ a b n))]
  exact (le_max_iff.mp (hl.trans hm)).elim (fun ht => ⟨w, hw, ht⟩) (fun ht => ⟨v, hv, ht⟩)

theorem speed_minimax (ha : 0 ≤ a) (hab : a ≤ b) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    (∀ est, ∃ w ∈ visible δ a b, resolution δ a b n ^ 2 / 32768 ≤ speedMse n est w) ∧
    (∃ dec : Code n → ℝ, ∀ w ∈ visible δ a b,
      speedMse n (dec ∘ summarize h.nonneg n) w ≤ speedUpper * resolution δ a b n ^ 2) := by
  have hd' := hd.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  exact ⟨h.speed_lower hab hδ hd, fun m => (decode hab hd' n m).2,
    fun _ => h.speed_upper ha hab hδ hd'⟩

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
