/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikePriorKL

/-! # Finite bounds for a relative entropy constraint on a prior mass

The second mass must be strictly interior. The first
can be zero or one. The lower bounds compare KL to
the relative entropy of the two unnormalized spike masses.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}

def divergence (q p : ℝ) := q * log (q / p) + (1 - q) * log ((1 - q) / (1 - p))

theorem mass_log_lower (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, zero_mul]
    linarith
  have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos h hy)) hx
  rwa [mul_sub, mul_one, inv_div, mul_div_cancel₀ _ h.ne'] at hh

theorem log_lower (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    q * log (q / p) + p - q ≤ divergence q p := by
  have h := mass_log_lower (sub_nonneg.mpr hq.2) (sub_pos.mpr hp.2)
  unfold divergence
  linarith only [h]

theorem nonneg (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    0 ≤ divergence q p := by
  linarith only [log_lower hp hq, mass_log_lower hq.1 hp.1]

theorem at_zero (hp : p ∈ Ioo (0 : ℝ) 1) : divergence 0 p = -log (1 - p) := by
  rw [divergence, zero_mul, zero_add, sub_zero, one_mul, log_div one_ne_zero
    (sub_pos.mpr hp.2).ne', log_one, zero_sub]

theorem at_center (p : ℝ) : divergence p p = 0 := by
  by_cases h : p = 0
  · simp [h, divergence]
  by_cases h' : 1 - p = 0
  · simp [divergence, h', div_self h]
  simp [divergence, div_self h, div_self h']

theorem zero_cost (hp : p ∈ Ioo (0 : ℝ) 1) (hh : p ≤ 1 / 2) :
    -log (1 - p) ∈ Icc p (2 * p) := by
  have h := sub_pos.mpr hp.2
  refine ⟨by linarith [log_le_sub_one_of_pos h], ?_⟩
  have he := one_sub_inv_le_log_of_pos h
  have ha : (1 - p)⁻¹ ≤ 1 + 2 * p := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith only [mul_nonneg hp.1.le (sub_nonneg.mpr hh)]
  linarith only [he, ha]

end Rati.SLT.BinaryEntropy
