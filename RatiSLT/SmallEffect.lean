/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ModelEffectProfile

/-! # Relative change under small latent odds

Control the error by the odds themselves. This estimate applies
even when the baseline cost per unit of posterior mass is large.
-/

noncomputable section
namespace Rati.SLT.ModelEffect
open Filter
open scoped Topology

variable {y x s ρ U : ℝ}

theorem Bounds.small (h : Bounds y x s ρ U) (hρ : ρ ≤ 1) :
    fraction ρ (y / s) - change y x ≤ ρ * (1 + 2 * U) := by
  have ha := h.base
  have hb := h.full
  have hs := h.mass
  have hr := h.odds
  have hu := h.factor
  let B := 2 * y + ρ * s
  have hp : 0 < B := by unfold B; positivity
  have h₁ : (1 - ρ / 2) * B ≤ 2 * (1 + ρ * U) * x := by
    unfold B
    linarith only [h.lower, mul_nonneg (sq_nonneg ρ) hs.le]
  have h₂ : 1 + ρ * U ≤ (1 - ρ / 2) * (1 + ρ * (1 + 2 * U)) := by
    linarith only [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hρ))
      (show 0 ≤ 1 + 2 * U by positivity)]
  have h₃ : B ≤ 2 * x * (1 + ρ * (1 + 2 * U)) := by
    rw [← mul_le_mul_iff_right₀ (show 0 < 1 - ρ / 2 by linarith only [hρ])]
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hb.le]
  have h₄ : y / x ≤ 2 * y / B * (1 + ρ * (1 + 2 * U)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hb hp]
    linarith only [mul_le_mul_of_nonneg_left h₃ ha.le]
  have he : fraction ρ (y / s) = 1 - 2 * y / B := by
    rw [fraction_ratio hr ha hs, one_sub_div hp.ne']
    unfold B
    ring
  have ht : 2 * y / B ≤ 1 := (div_le_one hp).mpr (le_add_of_nonneg_right (by positivity))
  rw [he, change]
  linarith only [h₄, mul_le_of_le_one_left (show 0 ≤ ρ * (1 + 2 * U) by positivity) ht]

variable {ι : Type*} {L : Filter ι} {Y X S T R V : ι → ℝ} {c k : ℝ}

theorem small_error (h : ∀ᶠ i in L, Bounds (Y i) (X i) (S i) (R i) (V i))
    (hv : Tendsto (fun i => R i * (1 + 2 * V i)) L (𝓝 0)) :
    Tendsto (fun i => fraction (R i) (Y i / S i) - change (Y i) (X i)) L (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (h.mono fun _ hi => sub_nonneg.mpr hi.le) ?_
  filter_upwards [h, hv.eventually (gt_mem_nhds zero_lt_one)] with i hi he
  exact hi.small ((le_mul_of_one_le_right hi.odds (le_add_of_nonneg_right
    (mul_nonneg zero_le_two hi.factor))).trans he.le)

theorem small_limit_iff (h : ∀ᶠ i in L, Bounds (Y i) (X i) (S i) (R i) (V i))
    (hv : Tendsto (fun i => R i * (1 + 2 * V i)) L (𝓝 0))
    (hc : 0 < c) (ht : Tendsto (fun i => T i * R i) L (𝓝 c)) (hk : 0 ≤ k) :
    Tendsto (fun i => change (Y i) (X i)) L (𝓝 (c * k / (2 + c * k))) ↔
      Tendsto (fun i => (T i * Y i / S i)⁻¹) L (𝓝 k) := by
  have he := small_error h hv
  have hf := fraction_limit_iff (h.mono fun _ hi => div_pos hi.base hi.mass)
    (h.mono fun _ hi => hi.odds) (mul_nonneg hc.le hk)
  constructor
  · intro hz
    have hs := hf.mp (by simpa only [sub_add_cancel, zero_add] using he.add hz)
    have hw := hs.div ht hc.ne'
    rw [mul_div_cancel_left₀ _ hc.ne'] at hw
    refine hw.congr' ?_
    filter_upwards [ht.eventually_ne hc.ne'] with i hi
    have hp := right_ne_zero_of_mul hi
    rw [Pi.div_apply]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp
  intro hz
  have hw := (ht.mul hz).congr' (f₂ := fun i => R i / (Y i / S i)) (by
    filter_upwards [ht.eventually_ne hc.ne'] with i hi
    have hp := left_ne_zero_of_mul hi
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp)
  simpa only [sub_sub_cancel, sub_zero] using (hf.mpr hw).sub he


theorem fraction_scale (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    fraction (t * ρ) (t * y / s) = fraction ρ (y / s) := by
  rw [mul_div_assoc, fraction, fraction, mul_left_comm (2 : ℝ) t, ← mul_add,
    mul_div_mul_left _ _ ht.ne']

theorem fraction_reciprocal (hr : 0 ≤ ρ) (hy : 0 < y) (hx : 0 < x) :
    |fraction ρ y - fraction ρ x| ≤ ρ / 2 * |y⁻¹ - x⁻¹| := by
  have he : fraction ρ y - fraction ρ x =
      ρ / 2 * (y⁻¹ - x⁻¹) * ((1 - fraction ρ y) * (1 - fraction ρ x)) := by
    rw [fraction_compl hr hy, fraction_compl hr hx]
    unfold fraction
    field_simp
    ring
  have h₁ := fraction_mem hr hy
  have h₂ := fraction_mem hr hx
  rw [he, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ ρ / 2 by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (by rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr h₂.2))]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr h₁.2) (sub_le_self _ h₂.1)).trans
          (sub_le_self _ h₁.1))

end Rati.SLT.ModelEffect
