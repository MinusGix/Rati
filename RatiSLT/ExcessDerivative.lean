/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExcessSquare

/-! # The right derivative reads off the outer mass

At a boundary atom the excess square has right derivative zero.
Moving the threshold to the right counts just the rewards beyond it.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

theorem excessSquare_slope (hr : 0 < r) (hs : s ∈ Ioo r (2 * r)) (x : ℝ) :
    ‖(excessSquare s x - excessSquare r x) / (s - r)‖ ≤ 3 := by
  rcases le_or_gt |x| r with hx | hx
  · rw [excessSquare_small (hx.trans hs.1.le), excessSquare_small hx]
    simp
  have h₁ := sub_pos.mpr hs.1
  have h₂ := hr.trans hx
  have h₃ := pow_le_pow_left₀ hr.le hs.1.le 2
  rw [Real.norm_eq_abs, abs_le, le_div_iff₀ h₁, div_le_iff₀ h₁,
    excessSquare_large hr.le hx.le, excessSquare, ← sub_mul, reciprocalWeight, ← div_eq_mul_inv,
    le_div_iff₀ h₂, div_le_iff₀ h₂]
  constructor
  · have h₄ := mul_le_mul_of_nonneg_right (show s + r ≤ 3 * |x| by
      linarith only [hs.2, hx]) h₁.le
    linarith only [h₄, le_max_left (x ^ 2 - s ^ 2) 0]
  have h₅ := pow_le_pow_left₀ hr.le hx.le 2
  rw [sq_abs] at h₅
  exact (sub_nonpos.mpr (max_le (sub_le_sub_left h₃ _) (sub_nonneg.mpr h₅))).trans
    (by positivity)

theorem excessSquare_right (hr : 0 < r) (x : ℝ) :
    Tendsto (fun s => (excessSquare s x - excessSquare r x) / (s - r))
      (𝓝[>] r) (𝓝 ((-(2 * r)) * outerWeight r x)) := by
  rcases le_or_gt |x| r with hx | hx
  · rw [outerWeight, indicator_of_notMem (show x ∉ outside r from hx.not_gt), mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [excessSquare_small (hx.trans (le_of_lt hs)), excessSquare_small hx, sub_self, zero_div]
  rw [outerWeight, indicator_of_mem (show x ∈ outside r from hx)]
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] r) (𝓝 r) := nhdsWithin_le_nhds
  have he := (ht.add_const r).neg.mul_const (reciprocalWeight x)
  rw [← two_mul] at he
  refine he.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with s hs
  rw [excessSquare_large (hr.trans hs.1).le hs.2.le, excessSquare_large hr.le hx.le,
    eq_div_iff (sub_pos.mpr hs.1).ne']
  ring

theorem excess_right (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) :
    HasDerivWithinAt (excess μ) ((-(2 * r)) * outerMass μ r) (Ici r) r := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope'
    (show r ∉ Ioi r by simp), outerMass, ← integral_const_mul]
  have he (s : ℝ) : slope (excess μ) r s =
      ∫ x in unitInterval, (excessSquare s x - excessSquare r x) / (s - r) ∂μ := by
    rw [slope_def_field, excess, excess, ← integral_sub (excess_integrable μ s)
      (excess_integrable μ r), integral_div]
  rw [funext he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 3)
    (Eventually.of_forall fun s => ?_) ?_ (integrable_const _)
    (ae_of_all _ (excessSquare_right hr))
  · exact ((excessSquare_measurable s).sub (excessSquare_measurable r)
      |>.div measurable_const).aestronglyMeasurable
  filter_upwards [Ioo_mem_nhdsGT (show r < 2 * r by linarith only [hr])] with s hs
  exact ae_of_all _ (excessSquare_slope hr hs)

end Rati.SLT.ProductModel.Edge
