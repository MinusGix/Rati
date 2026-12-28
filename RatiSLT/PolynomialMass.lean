/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polynomial prior mass at a typical point

Any finite measure on a finite dimensional real normed space is
polynomially thick at almost every point for that measure. Apply
Besicovitch differentiation with Haar measure in the numerator.
No density of the prior or its pushforward is required.
-/

noncomputable section
namespace Rati.SLT

open MeasureTheory Metric Filter
open scoped Topology ENNReal

def PolynomialMass {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (x : E) :=
  ∃ p : ℕ, ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ p ≤ μ.real (closedBall x r)

theorem polynomialMass_of_lower {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {x : E} {p : ℕ} {c : ℝ} (hc : 0 < c)
    (he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ p * c ≤ μ.real (closedBall x r)) :
    PolynomialMass μ x := by
  refine ⟨p+1, ?_⟩
  filter_upwards [he, Ioo_mem_nhdsGT hc] with r hr hs
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left hs.2.le (pow_nonneg hs.1.le _)).trans hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem ae_mass_lower (μ : Measure E) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ^ Module.finrank ℝ E * c ≤ μ.real (closedBall x r) := by
  let ρ : Measure E := Measure.addHaar
  let := (inferInstance : (Measure.addHaar : Measure E).IsAddHaarMeasure)
  have hp : 0 < ρ.real (ball 0 1) := ENNReal.toReal_pos
    (measure_ball_pos ρ 0 zero_lt_one).ne' measure_ball_ne_top
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ μ, Measure.rnDeriv_lt_top ρ μ]
    with x hx ht
  obtain ⟨C, hc, hc'⟩ := exists_between ht
  have hc₀ := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hc).ne' hc'.ne
  refine ⟨ρ.real (ball 0 1) / C.toReal, div_pos hp hc₀, ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with r hr hr'
  have hr₀ : 0 < r := hr'
  have hu : μ (closedBall x r) ≠ 0 := by
    intro he
    rw [he, div_eq_mul_inv, ENNReal.inv_zero,
      ENNReal.mul_top (measure_closedBall_pos ρ x hr₀).ne'] at hr
    exact hr.not_ge le_top
  have hm := (ENNReal.div_le_iff' hu (measure_ne_top μ _)).mp hr.le
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ _) hc'.ne) hm
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    Measure.addHaar_real_closedBall ρ x hr₀.le] at hh
  rwa [← mul_div_assoc, div_le_iff₀ hc₀]

theorem ae_polynomialMass (μ : Measure E) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, PolynomialMass μ x := by
  filter_upwards [ae_mass_lower μ] with x hx
  obtain ⟨c, hc, he⟩ := hx
  exact polynomialMass_of_lower hc he

end Rati.SLT
