/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SliceLimit

/-! # Normalizing the integrated likelihood by the direct evidence

The factor x multiplying the likelihood slice is exactly the
likelihood mass between -x and x. Concentration forces that fraction
of total mass to approach one for every fixed x > 0.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {F : ℝ → ℝ} {x : ℝ} {L : ℕ → ℝ → ℝ}

def sliceWeight (F : ℝ → ℝ) (x : ℝ) := (2 * direct F 1)⁻¹ * slice F x

theorem sliceWeight_continuous (hc : Continuous F) : Continuous (sliceWeight F) :=
  continuous_const.mul (continuous_slice hc)

theorem sliceWeight_pos (hc : Continuous F) (hp : ∀ x, 0 < F x) (x : ℝ) :
    0 < sliceWeight F x :=
  mul_pos (inv_pos.mpr (mul_pos zero_lt_two (direct_pos hc hp))) (slice_positive hc hp x)

theorem sliceWeight_zero (F : ℝ → ℝ) : sliceWeight F 0 = F 0 / direct F 1 := by
  have he : slice F 0 = 2 * F 0 := by
    simp only [slice, zero_mul]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [sliceWeight, he, ← div_eq_inv_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem sliceWeight_posterior (hc : Continuous F) (hp : ∀ x, 0 < F x) (μ : Measure ℝ) (g : ℝ → ℝ) :
    posteriorMean μ unitInterval g (sliceWeight F) = posteriorMean μ unitInterval g (slice F) :=
  posteriorMean_scale (inv_ne_zero (mul_pos zero_lt_two (direct_pos hc hp)).ne')

theorem sliceWeight_bounds (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (hx : x ∈ unitInterval) (hn : x ≠ 0) :
    reciprocalWeight x - directCost F * reciprocalWeight x ^ 3 ≤ sliceWeight F x ∧
      sliceWeight F x ≤ reciprocalWeight x := by
  have hu := abs_le.mpr hx
  have he : slice F |x| = slice F x := by
    rcases le_total 0 x with hh | hh
    · rw [abs_of_nonneg hh]
    rw [abs_of_nonpos hh, slice_even]
  have hl := slice_lower hc (fun x => (hp x).le) (abs_pos.mpr hn) hu
  have ht := slice_upper hc (fun x => (hp x).le) (abs_pos.mpr hn) hu
  rw [he] at hl ht
  have hd := direct_pos hc hp
  rw [sliceWeight, ← div_eq_inv_mul, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have h₁ : 2 * direct F 1 = ∫ x in unitInterval, F x := by
    simp only [direct, Pi.one_apply, one_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h₂ : directCost F * (2 * direct F 1) = ∫ x in unitInterval, x ^ 2 * F x := by
    rw [directCost, mul_left_comm, div_mul_cancel₀ _ hd.ne', direct,
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [reciprocalWeight]
  constructor
  · rw [sub_mul, mul_right_comm (directCost F), h₂, h₁, mul_comm |x|⁻¹]
    exact hl
  rw [h₁, mul_comm]
  exact ht

theorem DirectConcentration.slice_limit (hl : DirectConcentration L)
    (hz : Tendsto (fun n => L n 0 / ProductModel.direct (L n) 1) atTop atTop) :
    SliceLimit (fun n => sliceWeight (L n)) := by
  refine ⟨fun n => sliceWeight_continuous (hl.cont n),
    fun n => sliceWeight_pos (hl.cont n) (hl.pos n),
    fun n _ hx hn => (sliceWeight_bounds (hl.cont n) (hl.pos n) hx hn).2, ?_, ?_⟩
  · intro x hx hn
    have he := ((hl.small.mul_const (reciprocalWeight x ^ 3)).const_sub (reciprocalWeight x))
    rw [zero_mul, sub_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
      (fun n => (sliceWeight_bounds (hl.cont n) (hl.pos n) hx hn).1)
      (fun n => (sliceWeight_bounds (hl.cont n) (hl.pos n) hx hn).2)
  simp only [sliceWeight_zero]
  exact hz

end Rati.SLT.ProductModel
