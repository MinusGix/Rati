/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SlabVolume
import RatiSLT.WeightedPrediction

/-! # Comparing weighted learning coefficients on a slab

A larger decision cost gives a smaller power exponent, or
a larger logarithmic power when the exponents agree. The
underlying discrepancy stays fixed throughout.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory Asymptotics
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {π : Measure W} {K g : W → ℝ}
    {l m c r : ℝ} {x : W} {p : unitInterval}
variable {α : Type*} [MeasurableSpace α] {u : α → W} {σ : ProbabilityMeasure α}
    {l' m' : ℝ} {h : W → ℝ}

theorem volume_map (hu : Measurable u) (hK : Measurable K)
    (hv : HasLLCExponentsOn (σ : Measure α) univ (K ∘ u) l m) :
    HasLLCExponentsOn (σ.map u : Measure W) univ K l m := by
  have he : sublevelVol (σ.map u : Measure W) univ K =
      sublevelVol (σ : Measure α) univ (K ∘ u) := by
    funext t
    rw [sublevelVol, sublevelVol, univ_inter, univ_inter,
      ProbabilityMeasure.map_apply' _ hu.aemeasurable (measurableSet_le hK measurable_const)]
    rfl
  rwa [HasLLCExponentsOn, he]

theorem weighted_order [IsProbabilityMeasure π]
    (hh : BoundedReport h) (hK : Measurable K)
    (h₁ : HasLLCExponentsOn (weightedPrior π g) univ K l m)
    (h₂ : HasLLCExponentsOn (weightedPrior π h) univ K l' m')
    (he : ∀ w, g w ≤ h w) :
    l' < l ∨ l' = l ∧ m ≤ m' := by
  let _ := hh.finite_weight (π := π)
  apply lex_le_of_isBigO_llcScale
  refine h₁.2.trans (IsBigO.trans ?_ h₂.1)
  apply isBigO_of_le
  intro t
  rw [Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _),
    Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _)]
  apply ENNReal.toReal_mono (measure_ne_top (weightedPrior π h) _)
  have hs : MeasurableSet (univ ∩ {w | K w ≤ t}) :=
    MeasurableSet.univ.inter (measurableSet_le hK measurable_const)
  rw [weightedPrior, weightedPrior, withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (he w)

theorem volume_no_atom [IsFiniteMeasure π] (hv : HasLLCExponentsOn π univ K l m)
    (hl : 0 < l) (hx : K x = 0) : π {x} = 0 := by
  by_contra h
  have hp : 0 < π.real {x} := ENNReal.toReal_pos h (measure_ne_top _ _)
  have ht := hv.1.trans_tendsto (tendsto_llcScale_nhds_zero hl)
  obtain ⟨t, hh, hu⟩ := ((ht.eventually (gt_mem_nhds hp)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have he : {x} ⊆ univ ∩ {w | K w ≤ t} := singleton_subset_iff.mpr
    ⟨mem_univ _, hx.trans_le hu.1.le⟩
  exact hh.not_ge (measureReal_mono he)

end Rati.SLT.LawFamily
