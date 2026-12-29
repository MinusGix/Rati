/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailCostOrder

/-! # A continuous transform of the reward prior

The reciprocal-weighted positive part of the excess square has
no jump at a boundary atom. Its value there is zero. Its integral
can also be computed from the upper cost and the outer mass.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

def excessSquare (r x : ℝ) := max (x ^ 2 - r ^ 2) 0 * reciprocalWeight x

def excess (μ : Measure ℝ) (r : ℝ) := ∫ x in unitInterval, excessSquare r x ∂μ

theorem excessSquare_small (hr : |x| ≤ r) : excessSquare r x = 0 := by
  have hs := pow_le_pow_left₀ (abs_nonneg x) hr 2
  rw [sq_abs] at hs
  rw [excessSquare, max_eq_right (sub_nonpos.mpr hs), zero_mul]

theorem excessSquare_large (hr : 0 ≤ r) (hs : r ≤ |x|) :
    excessSquare r x = (x ^ 2 - r ^ 2) * reciprocalWeight x := by
  have ht := pow_le_pow_left₀ hr hs 2
  rw [sq_abs] at ht
  rw [excessSquare, max_eq_left (sub_nonneg.mpr ht)]

theorem excessSquare_bound (r x : ℝ) : ‖excessSquare r x‖ ≤ |x| := by
  rw [excessSquare, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (reciprocal_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (sq_nonneg r)) (sq_nonneg x))
    (reciprocal_nonneg x)).trans_eq (reciprocal_square x)

theorem excessSquare_measurable (r : ℝ) : Measurable (excessSquare r) := by
  unfold excessSquare reciprocalWeight
  fun_prop

variable [IsFiniteMeasure μ]

theorem excess_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    IntegrableOn (excessSquare r) unitInterval μ :=
  (continuous_abs (G := ℝ)).integrableOn_Icc.mono'
    (excessSquare_measurable r).aestronglyMeasurable (ae_of_all _ (excessSquare_bound r))

theorem excess_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (excess μ) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  unfold ContinuousAt excess
  refine tendsto_integral_filter_of_dominated_convergence abs
    (Eventually.of_forall fun s => (excessSquare_measurable s).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ (excessSquare_bound s))
    (continuous_abs (G := ℝ)).integrableOn_Icc (ae_of_all _ fun x => ?_)
  exact (show Continuous (fun s => excessSquare s x) by unfold excessSquare; fun_prop).tendsto r

theorem excess_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) :
    excess μ r = outerValue μ r (fun x => x ^ 2) - r ^ 2 * outerMass μ r := by
  have hi := outer_integrable μ hr
  rw [excess, outerValue, outerMass, ← integral_const_mul,
    ← integral_sub (square_integrable hi) (hi.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← sub_mul, outerWeight]
  rcases le_or_gt |x| r with hx | hx
  · rw [excessSquare_small hx, indicator_of_notMem (show x ∉ outside r from hx.not_gt),
      mul_zero]
  rw [excessSquare_large hr.le hx.le, indicator_of_mem (show x ∈ outside r from hx)]

theorem excess_pos (hr : 0 < r) (ho : 0 < outerMass μ r) : 0 < excess μ r :=
  (excess_eq μ hr).symm ▸ outer_gap hr ho

theorem excess_cost (hr : 0 < r) (ho : 0 < outerMass μ r) :
    excess μ r = (cost μ r 0 - r ^ 2) * outerMass μ r := by
  rw [excess_eq μ hr, cost, report_zero, sub_mul, div_mul_cancel₀ _ ho.ne']

theorem excess_origin (μ : Measure ℝ) : excess μ 0 = ∫ x in unitInterval, |x| ∂μ := by
  simp only [excess, excessSquare, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, max_eq_left (sq_nonneg _), reciprocal_square]

end Rati.SLT.ProductModel.Edge
