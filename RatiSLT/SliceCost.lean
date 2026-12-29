/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SlicePayoff

/-! # The inverse-mass criterion for posterior concentration

The normalization controls every centered continuous payoff whose
quotient by absolute reward is integrable. For the quadratic cost the
scaled limit is exactly the prior first absolute moment.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {g : ℝ → ℝ} {K : ℕ → ℝ → ℝ}

theorem reciprocal_square (x : ℝ) : x ^ 2 * reciprocalWeight x = |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [reciprocalWeight, ← sq_abs, sq, mul_inv_cancel_right₀ (abs_ne_zero.mpr hx)]

theorem priorCost_reciprocal (hf : inverseMass μ ≠ ∞) :
    priorCost μ reciprocalWeight = (∫ x in unitInterval, |x| ∂μ) / (inverseMass μ).toReal := by
  simp only [priorCost, posteriorMean, reciprocal_square, inverseMass_real hf]

namespace SliceLimit
variable [IsFiniteMeasure μ] (hs : SliceLimit K)
include hs

theorem scaled (hμ : μ unitInterval ≠ 0) (hg : Continuous g)
    (hi : IntegrableOn (fun x => (g x - g 0) * reciprocalWeight x) unitInterval μ) :
    Tendsto (fun n => (posteriorMean μ unitInterval g (K n) - g 0) * sliceMass μ K n)
      atTop (𝓝 (∫ x in unitInterval, (g x - g 0) * reciprocalWeight x ∂μ)) := by
  simp only [sliceMass, prior_gap hμ (hs.cont _) (hs.pos _) hg]
  refine tendsto_integral_of_dominated_convergence
    (fun x => |(g x - g 0) * reciprocalWeight x|) (fun n =>
      ((hg.sub continuous_const).mul (hs.cont n)).aestronglyMeasurable) hi.abs ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rcases eq_or_ne x 0 with rfl | hn
    · simp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hs.pos n x),
      abs_of_nonneg (reciprocal_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hs.bound n x hx hn) (abs_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rcases eq_or_ne x 0 with rfl | hn
  · simp
  exact (hs.away x hx hn).const_mul _

theorem scaled_cost (hμ : μ unitInterval ≠ 0) :
    Tendsto (fun n => priorCost μ (K n) * sliceMass μ K n) atTop
      (𝓝 (∫ x in unitInterval, |x| ∂μ)) := by
  have hg : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ => (x ^ 2 - 0 ^ 2) * reciprocalWeight x) unitInterval μ := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      reciprocal_square] using (continuous_abs (G := ℝ)).integrableOn_Icc
  simpa only [priorCost, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    reciprocal_square] using hs.scaled hμ hg hi

theorem infinite_cost (hμ : μ unitInterval ≠ 0) (hi : inverseMass μ = ∞) :
    Tendsto (fun n => priorCost μ (K n)) atTop (𝓝 0) := by
  refine ((hs.scaled_cost hμ).div_atTop (hs.infinite hi)).congr fun n => ?_
  exact mul_div_cancel_right₀ _ (hs.mass_pos hμ n).ne'

theorem infinite_payoff (hμ : μ unitInterval ≠ 0) (hi : inverseMass μ = ∞) (hg : Continuous g) :
    Tendsto (fun n => posteriorMean μ unitInterval g (K n)) atTop (𝓝 (g 0)) :=
  prior_payoff_limit hμ hs.cont hs.pos (hs.infinite_cost hμ hi) hg

theorem finite_cost (hμ : μ unitInterval ≠ 0) (hf : inverseMass μ ≠ ∞) :
    Tendsto (fun n => priorCost μ (K n)) atTop
      (𝓝 ((∫ x in unitInterval, |x| ∂μ) / (inverseMass μ).toReal)) := by
  rw [inverseMass_real hf]
  refine ((hs.scaled_cost hμ).div (hs.finite hf) (reciprocal_integral_pos hμ hf).ne').congr
    fun n => ?_
  exact mul_div_cancel_right₀ _ (hs.mass_pos hμ n).ne'

theorem cost_iff (hμ : μ unitInterval ≠ 0) :
    Tendsto (fun n => priorCost μ (K n)) atTop (𝓝 0) ↔ inverseMass μ = ∞ := by
  refine ⟨fun he => ?_, hs.infinite_cost hμ⟩
  by_contra hf
  have h := tendsto_nhds_unique (hs.finite_cost hμ hf) he
  rw [inverseMass_real hf] at h
  exact (div_pos (offZero_of_finite hμ hf).abs_pos (reciprocal_integral_pos hμ hf)).ne' h

end SliceLimit
end Rati.SLT.ProductModel
