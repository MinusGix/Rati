/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SlabVolume
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # The density ratio of spike and slab priors with common components

Assume the slab gives no mass to the distinguished point.
The derivative takes one value on the spike and another
on the slab, even when the slab has other atoms.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {x : W} {σ : ProbabilityMeasure W} {p q : unitInterval}

open scoped Classical in
def spikeRatio (x : W) (p q : unitInterval) (w : W) :=
  if w = x then ENNReal.ofReal (p.val / q.val) else
    ENNReal.ofReal ((1 - p.val) / (1 - q.val))

theorem spikeRatio_measurable (x : W) (p q : unitInterval) :
    Measurable (spikeRatio x p q) :=
  Measurable.ite (measurableSet_singleton x) measurable_const measurable_const

omit [MeasurableSingletonClass W] in
theorem spikeRatio_ae (hx : (σ : Measure W) {x} = 0) (p q : unitInterval) :
    spikeRatio x p q =ᵐ[(σ : Measure W)]
      fun _ => ENNReal.ofReal ((1 - p.val) / (1 - q.val)) := by
  have hh : ∀ᵐ w ∂(σ : Measure W), w ≠ x := by
    simp only [ae_iff, not_not]
    exact hx
  filter_upwards [hh] with w hw using by simp [spikeRatio, hw]

theorem spike_withDensity (hx : (σ : Measure W) {x} = 0) (p : unitInterval)
    (hq : q.val ∈ Ioo (0 : ℝ) 1) :
    (spikeSlab x q σ : Measure W).withDensity (spikeRatio x p q) =
      (spikeSlab x p σ : Measure W) := by
  change (ENNReal.ofReal q.val • Measure.dirac x +
      ENNReal.ofReal (1 - q.val) • (σ : Measure W)).withDensity _ =
    ENNReal.ofReal p.val • Measure.dirac x + ENNReal.ofReal (1 - p.val) • (σ : Measure W)
  rw [withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure,
    dirac_withDensity' (spikeRatio_measurable _ _ _), withDensity_congr_ae (spikeRatio_ae hx p q),
    withDensity_const, smul_smul, smul_smul]
  simp only [spikeRatio, ite_true, ← ENNReal.ofReal_mul hq.1.le,
    ← ENNReal.ofReal_mul (sub_pos.mpr hq.2).le, mul_div_cancel₀ _ hq.1.ne',
    mul_div_cancel₀ _ (sub_pos.mpr hq.2).ne']

theorem spike_ac (hx : (σ : Measure W) {x} = 0) (p : unitInterval)
    (hq : q.val ∈ Ioo (0 : ℝ) 1) :
    (spikeSlab x p σ : Measure W) ≪ (spikeSlab x q σ : Measure W) := by
  rw [← spike_withDensity hx p hq]
  exact withDensity_absolutelyContinuous _ _

theorem spike_llr (hx : (σ : Measure W) {x} = 0) (p : unitInterval)
    (hq : q.val ∈ Ioo (0 : ℝ) 1) :
    llr (spikeSlab x p σ : Measure W) (spikeSlab x q σ : Measure W)
      =ᵐ[(spikeSlab x p σ : Measure W)] fun w => log (spikeRatio x p q w).toReal := by
  apply (spike_ac hx p hq).ae_le
  rw [← spike_withDensity hx p hq]
  filter_upwards [Measure.rnDeriv_withDensity (spikeSlab x q σ : Measure W)
    (spikeRatio_measurable x p q)] with w hw
  simp only [llr_def, hw]

end Rati.SLT.LawFamily
