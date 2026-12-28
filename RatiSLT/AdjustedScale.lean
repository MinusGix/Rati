/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedWindow

/-! # Scales of direct and latent moment contributions -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory

def momentScale (j p : ℝ) := (2 / j) ^ ((p + 1) / 2) / (p + 1)

def combinedScale (j ρ p : ℝ) := momentScale j p + ρ / p * momentScale j 0

section

variable {t j ρ : ℝ}

theorem momentScale_pos (hj : 0 < j) (hp : 0 ≤ p) : 0 < momentScale j p := by
  unfold momentScale
  positivity

theorem combinedScale_pos (hj : 0 < j) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    0 < combinedScale j ρ p :=
  add_pos_of_pos_of_nonneg (momentScale_pos hj hp.le)
    (mul_nonneg (div_nonneg hρ hp.le) (momentScale_pos hj le_rfl).le)

theorem momentScale_ratio (hj : 0 < j) (hp : 0 ≤ p) :
    momentScale j p / momentScale j 0 = (2 / j) ^ (p / 2) / (p + 1) := by
  have hv : 0 < 2 / j := by positivity
  simp only [momentScale, zero_add, div_one, show (p + 1) / 2 = p / 2 + 1 / 2 by ring,
    Real.rpow_add hv]
  field_simp

theorem momentScale_bound (hj : 0 < j) (ht : j ≤ t) (hp : 0 ≤ p) :
    1 ≤ momentScale j p * ((p + 1) * t ^ ((p + 1) / 2)) := by
  have ht' := hj.trans_le ht
  have hh : 1 ≤ 2 / j * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hj]
    linarith only [ht, ht']
  rw [momentScale, ← mul_assoc, div_mul_cancel₀ _ (by positivity),
    ← Real.mul_rpow (by positivity) ht'.le]
  exact Real.one_le_rpow hh (by positivity)

end

theorem relaxed_scale (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) :
    Tendsto (fun n => momentScale (atomPrecision D (relaxedOdds D R) n) p /
      momentScale (atomPrecision D R n) p) atTop (𝓝 1) := by
  have he := h.relaxed_log.rpow_const (p := (p + 1) / 2) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at he
  refine he.congr' ?_
  filter_upwards [(h.window ht).basic, (h.relaxed.window ht).basic] with n hn hm
  have hj := zero_lt_one.trans hn.2.1
  have hk := zero_lt_one.trans hm.2.1
  rw [momentScale, momentScale, div_div_div_cancel_right₀ (by positivity),
    ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  have hu := Real.log_pos hn.1
  have hv := Real.log_pos hm.1
  unfold atomPrecision
  field_simp [(time_pos (D n)).ne']

theorem momentScale_small (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 < p) :
    Tendsto (fun n => momentScale (atomPrecision D R n) p /
      momentScale (atomPrecision D R n) 0) atTop (𝓝 0) := by
  have hw := h.window ht
  have hh := (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hw.narrows).rpow_const
    (Or.inr (half_pos hp).le)).div_const (p + 1)
  rw [Real.zero_rpow (half_pos hp).ne', zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [hw.basic] with n hn
  exact (momentScale_ratio (zero_lt_one.trans hn.2.1) hp.le).symm

theorem combinedScale_bound {j t ρ : ℝ} (hj : 0 < j) (ht : j ≤ t) (hp : 0 < p)
    (hρ : 0 ≤ ρ) (hp' : p + 1 ≤ t) (ha : allowance t ≤ t) :
    1 + ρ * allowance t ≤ combinedScale j ρ p * t ^ (p + 3) := by
  have ht' : 1 ≤ t := by linarith only [hp, hp']
  have h₀ := hj.trans_le ht
  have hv (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ p) :
      1 ≤ momentScale j q * t ^ ((p + 1) / 2) * (q + 1) := by
    have hh := momentScale_bound hj ht hq
    have hm := Real.rpow_le_rpow_of_exponent_le ht' (show (q + 1) / 2 ≤ (p + 1) / 2 by linarith)
    have hle := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
      (by positivity)) (momentScale_pos hj hq).le)
    rwa [mul_comm (q + 1), ← mul_assoc] at hle
  have hh := Real.rpow_le_rpow_of_exponent_le ht' (show (p + 1) / 2 + 2 ≤ p + 3 by linarith)
  rw [Real.rpow_add h₀, Real.rpow_two] at hh
  rw [combinedScale, add_mul, mul_assoc (ρ / p)]
  refine add_le_add ?_ ?_
  · refine (hv p hp.le le_rfl).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (hp'.trans (le_self_pow₀ ht' (by decide))) (by positivity)).trans hh)
      (momentScale_pos hj hp.le).le
  have hz := hv 0 le_rfl hp.le
  rw [zero_add, mul_one] at hz
  have hm : p * allowance t ≤ momentScale j 0 * t ^ (p + 3) := by
    refine (mul_le_mul_of_nonneg_left ha hp.le).trans ?_
    refine (mul_le_mul_of_nonneg_right (show p ≤ t by linarith) h₀.le).trans ?_
    rw [← sq]
    refine (le_mul_of_one_le_left (sq_nonneg t) hz).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (momentScale_pos hj le_rfl).le
  simpa only [← mul_assoc, div_mul_cancel₀ _ hp.ne'] using
    mul_le_mul_of_nonneg_left hm (div_nonneg hρ hp.le)

end Rati.SLT.DiscountProbe.Local
