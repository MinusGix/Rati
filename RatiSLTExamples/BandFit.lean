/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandWindows

/-!
# Fitting from two windows with an unknown exponent

The same two window locations work at every true parameter with
speed in [0,b]. The error bound is uniform in b, including b = 1 / 2.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Contrast Set

def band (a b : ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc a b

def pair (b : ℝ) (n : ℕ) (j : Bool) := window b n (if j then 0 else 2)

def separationConst := curvature * Real.exp (-12) / 3

def sensitivity (b : ℝ) (n : ℕ) := separationConst * info b n / load b n

def fit (b : ℝ) (n : ℕ) :=
  read (band 0 b) (predictor n) Prod.fst (pair b n) (sensitivity b n) ∘ observe (pair b n)

theorem separationConst_pos : 0 < separationConst :=
  div_pos (mul_pos curvature_pos (Real.exp_pos _)) (by norm_num)

variable {a b : ℝ} {n : ℕ} {w v : ℝ × ℝ}

theorem band_mono (ha : 0 ≤ a) (hw : w ∈ band a b) : w ∈ band 0 b :=
  ⟨hw.1, ha.trans hw.2.1, hw.2.2⟩

theorem band_domain (hb : b ≤ 1 / 2) (hw : w ∈ band 0 b) : w ∈ domain :=
  ⟨hw.1, hw.2.1, hw.2.2.trans hb⟩

theorem predictor_at (b : ℝ) (w : ℝ × ℝ) (i : Fin n) :
    predictor n w i = cumulative (decay b) n i *
      ((↑(i.val + 1) : ℝ) ^ (b - w.2) * w.1) := by
  rw [predictor, cumulative, decay_factor w.2 b]
  ring

namespace Valid

variable (h : Valid b n)
include h

theorem sensitivity_pos : 0 < sensitivity b n := div_pos (mul_pos separationConst_pos h.ip) h.hp

theorem pair_upper (j : Bool) : strength (pair b n j) ≤ 10 * info b n :=
  (window_le _ _ _).trans h.info_upper

private theorem pair_separation (hr : 0 ≤ w.1 - v.1)
    {j : Bool} {z u : ℝ × ℝ} (hz : z ∈ band 0 b) (hu : u ∈ band 0 b)
    (hs : ∀ i : Fin n, inside b n (if j then 0 else 2) i →
      (w.1 - v.1) / (1 + 2 * load b n) ≤
        (↑(i.val + 1) : ℝ) ^ (b - z.2) * z.1 - (↑(i.val + 1) : ℝ) ^ (b - u.2) * u.1) :
    sensitivity b n * |w.1 - v.1| ≤
      |drift (predictor n z) (pair b n j) - drift (predictor n u) (pair b n j)| := by
  let r := (w.1 - v.1) / (1 + 2 * load b n)
  have hp := h.hp
  have hc := curvature_pos
  have hi := h.ip
  have h₁ : 0 ≤ r := div_nonneg hr (by positivity)
  have hg : Real.exp (-12) / 2 * info b n ≤ strength (pair b n j) :=
    h.window_lower (by cases j <;> norm_num : (if j then (0 : ℝ) else 2) ∈ Icc 0 2)
  have ht := drift_lower (band_domain h.subcritical hz) (band_domain h.subcritical hu)
    h₁ (pair b n j) (by
      intro i
      rw [pair, window]
      by_cases h₀ : inside b n (if j then 0 else 2) i
      · rw [ite_eq_left h₀]
        right
        have hx : 0 < cumulative (decay b) n i := Real.rpow_pos_of_pos (by positivity) _
        rw [predictor_at b z, predictor_at b u, ← mul_sub]
        exact ⟨hx, mul_le_mul_of_nonneg_left (hs i h₀) hx.le⟩
      · exact Or.inl (ite_eq_right h₀))
  refine le_trans ?_ (ht.trans (le_abs_self _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * curvature)) h₁)
  rw [abs_of_nonneg hr, sensitivity, separationConst]
  unfold r
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.four hr, hr]

private theorem ordered (hw : w ∈ band 0 b) (hv : v ∈ band 0 b) (hx : v.1 ≤ w.1) :
    ∃ j, sensitivity b n * |w.1 - v.1| ≤
      |drift (predictor n w) (pair b n j) - drift (predictor n v) (pair b n j)| := by
  have ht : Real.log (edge b n 2) ≤
      load b n * (Real.log (edge b n 1) - Real.log (edge b n 2)) := by
    simp only [edge, Real.log_exp]
    linarith only [h.product, h.wp]
  have he := power_split_of_log hx (sub_nonneg.mpr hw.2.2) (sub_nonneg.mpr hv.2.2)
    (h.edge_one (by norm_num)) (h.edge_anti (by norm_num)) h.hp ht
  rcases he with hl | hl
  · refine ⟨false, h.pair_separation (sub_nonneg.mpr hx) hw hv (fun i hi => ?_)⟩
    exact hl _ ⟨by norm_cast; omega, (age_bounds hi).2⟩
  · refine ⟨true, ?_⟩
    rw [abs_sub_comm (drift _ _)]
    refine h.pair_separation (sub_nonneg.mpr hx) hv hw (fun i hi => ?_)
    apply hl
    simpa only [ite_true, zero_add] using (age_bounds hi).1.le

theorem separates : Separates (band 0 b) (predictor n) Prod.fst (pair b n) (sensitivity b n) := by
  intro w hw v hv
  rcases le_total v.1 w.1 with hx | hx
  · exact h.ordered hw hv hx
  · obtain ⟨j, hj⟩ := h.ordered hv hw hx
    exact ⟨j, by rwa [abs_sub_comm, abs_sub_comm (drift _ _)]⟩

theorem fit_upper (hw : w ∈ band 0 b) :
    mse n (fit b n) w ≤ (20 / separationConst ^ 2) * (load b n ^ 2 / info b n) := by
  refine (h.separates.risk h.sensitivity_pos hw).trans ?_
  have ht : (∑ j, strength (pair b n j)) ≤ 20 * info b n := by
    rw [Fintype.sum_bool]
    linarith only [h.pair_upper true, h.pair_upper false]
  refine (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
  have hc := separationConst_pos
  have hp := h.hp
  have hi := h.ip
  unfold sensitivity
  field_simp

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
