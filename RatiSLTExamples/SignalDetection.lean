/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorContraction
import RatiSLTExamples.SignalGeometry

/-!
# Testing nonzero signals against arbitrary nonnegative speeds

One of two contrasts detects the squared clipped error times the
information at the true speed. The comparison includes alternatives
with speeds greater than 1 / 2.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open BinaryRegression Contrast Set

def coefficient (x : ℝ) := (curvature * Real.exp (-12) * |x| / 16) ^ 2 / 160

def level (x b : ℝ) (n : ℕ) (w : ℝ × ℝ) :=
  coefficient x * info b n * error x b n w ^ 2

variable {x b : ℝ} {n : ℕ} {w : ℝ × ℝ}

theorem coefficient_pos (hx : x ≠ 0) : 0 < coefficient x := by
  have hc := curvature_pos
  unfold coefficient
  positivity

theorem bounded (hw : |w.1| ≤ 1) (ha : 0 ≤ w.2) (i : Fin n) : |predictor n w i| ≤ 1 := by
  rw [predictor, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans (abs_decay_le_one ha (Nat.succ_pos _))

private theorem oriented (hx : x ≠ 0) (w : ℝ × ℝ) (n : ℕ) :
    ∃ j : Bool,
      (∀ i : Fin n, inside b n (if j then 0 else 2) i →
        |x| * (error x b n w / 16) ≤ x * relativeAt x b n w i - x) ∨
      (∀ i : Fin n, inside b n (if j then 0 else 2) i →
        |x| * (error x b n w / 16) ≤ x - x * relativeAt x b n w i) := by
  obtain ⟨j, hr⟩ := relative_window x b n w
  refine ⟨j, ?_⟩
  rcases hx.lt_or_gt with hs | hs
  · rw [abs_of_neg hs]
    rcases hr with hr | hr
    · exact Or.inr fun i hi => by linarith only [mul_le_mul_of_nonpos_left (hr i hi) hs.le]
    · exact Or.inl fun i hi => by linarith only [mul_le_mul_of_nonpos_left (hr i hi) hs.le]
  · rw [abs_of_pos hs]
    rcases hr with hr | hr
    · exact Or.inl fun i hi => by linarith only [mul_le_mul_of_nonneg_left (hr i hi) hs.le]
    · exact Or.inr fun i hi => by linarith only [mul_le_mul_of_nonneg_left (hr i hi) hs.le]

namespace Valid

variable (h : Valid b n)
include h

theorem level_nonneg (x : ℝ) (w : ℝ × ℝ) : 0 ≤ level x b n w := by
  have hi := h.ip
  unfold level coefficient
  positivity

theorem signal_contrast (hx : |x| ≤ 1) (hx' : x ≠ 0) (hw : |w.1| ≤ 1) (ha : 0 ≤ w.2) :
    ∃ j, curvature * Real.exp (-12) * |x| / 16 * info b n * error x b n w ≤
      |drift (predictor n w) (pair b n j) - drift (predictor n (x,b)) (pair b n j)| := by
  obtain ⟨j, he⟩ := oriented (b := b) hx' w n
  have hc := curvature_pos
  let r := |x| * (error x b n w / 16)
  have hr : 0 ≤ r := mul_nonneg (abs_nonneg _) (div_nonneg (error_mem _ _ _ _).1 (by norm_num))
  have hb : Real.exp (-12) / 2 * info b n ≤ strength (pair b n j) :=
    h.window_lower (by cases j <;> norm_num : (if j then (0 : ℝ) else 2) ∈ Icc 0 2)
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * curvature)) hr
  have hm (i : Fin n) : 0 < cumulative (decay b) n i := Real.rpow_pos_of_pos (by positivity) _
  have ht (i : Fin n) : predictor n (x,b) i = cumulative (decay b) n i * x := rfl
  refine ⟨j, le_trans (le_of_eq ?_) (hu.trans ?_)⟩
  · unfold r
    ring
  rcases he with he | he
  · refine (drift_lower_of_bounds (bounded hw ha)
      (bounded (w := (x,b)) hx h.nonneg) hr _ ?_).trans (le_abs_self _)
    intro i
    rw [pair, window, predictor_relative (b := b) hx', ht, ← mul_sub]
    by_cases hh : inside b n (if j then 0 else 2) i
    · rw [ite_eq_left hh]
      exact Or.inr ⟨hm i, mul_le_mul_of_nonneg_left (he i hh) (hm i).le⟩
    exact Or.inl (ite_eq_right hh)
  · rw [abs_sub_comm]
    refine (drift_lower_of_bounds (bounded (w := (x,b)) hx h.nonneg)
      (bounded hw ha) hr _ ?_).trans (le_abs_self _)
    intro i
    rw [pair, window, ht, predictor_relative (b := b) hx', ← mul_sub]
    by_cases hh : inside b n (if j then 0 else 2) i
    · rw [ite_eq_left hh]
      exact Or.inr ⟨hm i, mul_le_mul_of_nonneg_left (he i hh) (hm i).le⟩
    exact Or.inl (ite_eq_right hh)

theorem detect (hx : |x| ≤ 1) (hx' : x ≠ 0) (hw : |w.1| ≤ 1) (ha : 0 ≤ w.2) :
    Detects (predictor n (x,b)) (predictor n w) (pair b n) (10 * info b n) (level x b n w) := by
  obtain ⟨j, hj⟩ := h.signal_contrast hx hx' hw ha
  have hi := h.ip
  have he := (error_mem x b n w).1
  have hc := curvature_pos
  have hs := pow_le_pow_left₀ (by positivity) hj 2
  rw [sq_abs] at hs
  refine ⟨j, le_trans (le_of_eq ?_) hs⟩
  unfold level coefficient
  ring

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
