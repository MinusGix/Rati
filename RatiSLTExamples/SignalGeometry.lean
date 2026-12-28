/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalSeparation
import RatiSLTExamples.BandSpread

/-!
# A local coordinate system for the observable signal and speed

At nonzero true signal x and true speed b, compare the candidate's
predictor at the final age with the true predictor there. Also compare
the exponents in units of the inverse width. Their maximum, clipped
at one, is visible in one of the two weighted counts.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Set

def terminal (x b : ℝ) (n : ℕ) (w : ℝ × ℝ) :=
  w.1 * Real.exp (Real.log n * (b - w.2)) / x

def error (x b : ℝ) (n : ℕ) (w : ℝ × ℝ) :=
  deviation (terminal x b n w) ((b - w.2) * width b n)

def relativeAt (x b : ℝ) (n : ℕ) (w : ℝ × ℝ) (i : Fin n) :=
  terminal x b n w * Real.exp (-((b - w.2) * lag n i))

variable {x b k : ℝ} {n : ℕ} {w : ℝ × ℝ}

theorem error_mem (x b : ℝ) (n : ℕ) (w : ℝ × ℝ) :
    error x b n w ∈ Icc (0 : ℝ) 1 := deviation_mem _ _

theorem predictor_relative (hx : x ≠ 0) (w : ℝ × ℝ) (i : Fin n) :
    predictor n w i = cumulative (decay b) n i * (x * relativeAt x b n w i) := by
  rw [predictor_at b, relativeAt, terminal, ← mul_assoc x, mul_div_cancel₀ _ hx, mul_assoc,
    ← Real.exp_add, Real.rpow_def_of_pos (by positivity), lag]
  rw [show Real.log n * (b - w.2) + -((b - w.2) * (Real.log n -
    Real.log (↑(i.val + 1) : ℝ))) = Real.log (↑(i.val + 1) : ℝ) * (b - w.2) by ring]
  ring

theorem lag_inside {i : Fin n} (hi : inside b n k i) :
    k * width b n ≤ lag n i ∧ lag n i ≤ (k+1) * width b n := by
  have hl := Real.log_le_log (Real.exp_pos _) (age_bounds hi).1.le
  have hu := Real.log_le_log (by positivity) (age_bounds hi).2
  unfold edge at hu
  rw [Real.log_exp] at hl hu
  unfold lag
  constructor <;> linarith only [hl, hu]

theorem scaled_lag {i : Fin n} (hi : inside b n k i) (d : ℝ) :
    d * lag n i ∈ Icc (min (k * (d * width b n)) ((k+1) * (d * width b n)))
      (max (k * (d * width b n)) ((k+1) * (d * width b n))) := by
  obtain ⟨hl, hu⟩ := lag_inside hi
  rcases le_total 0 d with hd | hd
  · exact ⟨(min_le_left _ _).trans (by linarith only [mul_le_mul_of_nonneg_left hl hd]),
      le_trans (by linarith only [mul_le_mul_of_nonneg_left hu hd]) (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonpos_left hu hd]),
      le_trans (by linarith only [mul_le_mul_of_nonpos_left hl hd]) (le_max_left _ _)⟩

theorem relative_window (x b : ℝ) (n : ℕ) (w : ℝ × ℝ) :
    ∃ j : Bool,
      (∀ i : Fin n, inside b n (if j then 0 else 2) i →
        1 + error x b n w / 16 ≤ relativeAt x b n w i) ∨
      (∀ i : Fin n, inside b n (if j then 0 else 2) i →
        relativeAt x b n w i ≤ 1 - error x b n w / 16) := by
  have he {i : Fin n} (hi : inside b n 0 i) := scaled_lag hi (b - w.2)
  have hl {i : Fin n} (hi : inside b n 2 i) := scaled_lag hi (b - w.2)
  simp only [zero_mul, zero_add, one_mul] at he
  norm_num only [show (2 : ℝ) + 1 = 3 by norm_num] at hl
  rcases ratio_split (terminal x b n w) ((b - w.2) * width b n) with h | h | h | h
  · exact ⟨true, Or.inl fun i hi => h _ (he hi)⟩
  · exact ⟨true, Or.inr fun i hi => h _ (he hi)⟩
  · exact ⟨false, Or.inl fun i hi => h _ (hl hi)⟩
  · exact ⟨false, Or.inr fun i hi => h _ (hl hi)⟩

theorem parameter_bounds (h : Valid b n) (hx : |x| ≤ 1) (hx' : x ≠ 0)
    (hw : |w.1| ≤ 1) (he : error x b n w < 1) :
    |b - w.2| * width b n ≤ error x b n w ∧
    |w.1 - x| ≤ (1 + load b n) * error x b n w := by
  let r := error x b n w
  let z := terminal x b n w
  have hu : max |z - 1| |(b - w.2) * width b n| ≤ r := by
    change _ ≤ min 1 _
    exact le_min (by exact (lt_of_not_ge fun hh => he.not_ge (le_min le_rfl hh)).le)
      le_rfl
  rw [abs_mul, abs_of_pos h.wp] at hu
  obtain ⟨hz, hd⟩ := max_le_iff.mp hu
  refine ⟨hd, ?_⟩
  let D := Real.log n * (b - w.2)
  have hd' : |D| ≤ load b n * r := by
    rw [show D = _ from rfl, abs_mul, abs_of_pos h.lp, ← h.product]
    linarith only [mul_le_mul_of_nonneg_left hd h.hp.le]
  have hz' : |w.1 * Real.exp D - x| ≤ r := by
    have hu' : w.1 * Real.exp D - x = x * (z - 1) := by
      unfold z
      rw [mul_sub, mul_one, terminal, mul_div_cancel₀ _ hx']
    rw [hu', abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hz
  rw [add_mul, one_mul]
  rcases le_total D 0 with hl | hl
  · have hb : |w.1 - w.1 * Real.exp D| ≤ |D| := by
      rw [← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hl))]
      refine (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hl)) hw).trans ?_
      linarith only [Real.add_one_le_exp D, neg_le_abs D]
    exact (abs_sub_le _ _ _).trans (by linarith only [hb, hz', hd'])
  · have hh : w.1 - x = (w.1 * Real.exp D - x) * Real.exp (-D) - x * (1 - Real.exp (-D)) := by
      rw [sub_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    have hp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)
    rw [hh]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.mpr hp)]
    refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hp).trans hz')
      ((mul_le_of_le_one_left (sub_nonneg.mpr hp) hx).trans ?_)
    linarith only [Real.add_one_le_exp (-D), le_abs_self D, hd']

end Rati.SLT.DiscountProbe.Ages.SpeedBand
