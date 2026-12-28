/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionCrossover
import RatiSLT.AdaptiveReversal

/-! # A common reversal policy for every critical latent weight

The crossover budget is strictly decreasing in the scaled latent
odds c. Its right limit at zero is attained as a universal budget,
even though there is no reversal at zero itself.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology

open Selection

variable {a c : ℝ}

def effective (c : ℝ) := shiftedHarmonic (gaussianReal 0 1) normalRisk (c / 2)

def crossover (c : ℝ) := crossing (gaussianReal 0 1) normalEvidence normalRisk (c / 2)

theorem normalComparison : Comparison (gaussianReal 0 1) normalEvidence normalRisk :=
  ⟨normalModel, ⟨1, zero_lt_one, fun _ => le_add_of_nonneg_right (sq_nonneg _)⟩,
    fun r he => normalRisk_high r (he.mono fun _ h => h.le)⟩

theorem effective_mem (hc : 0 ≤ c) : effective c ∈ Ioo (1 : ℝ) 2 := by
  have m := normalComparison
  have hh := div_nonneg hc zero_le_two
  refine ⟨m.report.strict_lower m.varying hh (fun _ => le_add_of_nonneg_right (sq_nonneg _)),
    (m.report.lt_mean m.varying hh).trans_eq ?_⟩
  exact m.toModel.zero.symm.trans adaptiveScale_zero

theorem effective_zero :
    effective 0 = (∫ z, (1 + z ^ 2)⁻¹ ∂gaussianReal 0 1)⁻¹ := by
  simp [effective, shiftedHarmonic, reciprocalMean, normalRisk]

theorem gaussianEffect_eq (c : ℝ) : gaussianEffect c = ModelEffect.fraction c (effective c) := by
  have he (u : ℝ) : ModelEffect.fraction c u = c / 2 / (u + c / 2) := by
    rw [← mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num), mul_add]
    simp only [ModelEffect.fraction, mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  rw [gaussianEffect, he, effective, ← PositiveReport.fraction_mean]
  exact integral_congr_ae (ae_of_all _ fun z => he (normalRisk z))

theorem crossover_pos (hc : 0 ≤ c) : 0 < crossover c :=
  normalComparison.pos (div_nonneg hc zero_le_two)

theorem crossover_scale (hc : 0 ≤ c) : adaptiveScale (crossover c) = effective c :=
  normalComparison.eq (div_nonneg hc zero_le_two)

theorem crossover_eq (hc : 0 ≤ c) : adaptiveEffect c (crossover c) = gaussianEffect c := by
  rw [adaptiveEffect, crossover_scale hc, gaussianEffect_eq]

theorem crossover_strict : StrictAntiOn crossover (Ici 0) := by
  intro x hx y hy hxy
  exact normalComparison.strict
    (div_nonneg (mem_Ici.mp hx) two_pos.le) (div_nonneg (mem_Ici.mp hy) two_pos.le)
    (div_lt_div_of_pos_right hxy two_pos)

theorem crossover_continuous : ContinuousOn crossover (Ici 0) :=
  normalComparison.continuous.comp (continuousOn_id.div_const 2)
    fun _ hx => div_nonneg (mem_Ici.mp hx) two_pos.le

theorem crossover_top : Tendsto crossover atTop (𝓝 0) :=
  normalComparison.top.comp (tendsto_id.atTop_div_const two_pos)

theorem crossover_lt (hc : 0 < c) (ha : 0 ≤ a) :
    gaussianEffect c < adaptiveEffect c a ↔ crossover c < a := by
  rw [← crossover_eq hc.le]
  exact (adaptiveEffect_strict hc).lt_iff_lt (crossover_pos hc.le).le ha

theorem universal_iff (ha : 0 ≤ a) :
    (∀ c > 0, gaussianEffect c < adaptiveEffect c a) ↔ crossover 0 ≤ a := by
  constructor
  · intro h
    refine le_of_tendsto ((crossover_continuous 0 self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ((crossover_lt hx ha).mp (h x hx)).le
  intro hh c hc
  exact (crossover_lt hc ha).mpr ((crossover_strict self_mem_Ici hc.le hc).trans_le hh)

end Rati.SLT.DiscountProbe.Local
