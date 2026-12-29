/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationMean
import RatiSLT.LossWeight
import Mathlib.MeasureTheory.Constructions.UnitInterval
import SLT.VolumeScaling.PowerComp

/-! # A spike plus a continuous component

Adding an atom at zero cost leaves cost-weighted sublevel
exponents unchanged. If cost on the remaining prior is a power
of the discrepancy, that power shifts the learning coefficient
and leaves the logarithmic multiplicity unchanged.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory Asymptotics
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {π : Measure W} {K g : W → ℝ}
    {l m c r : ℝ} {x : W} {p : unitInterval}

theorem volume_smul (h : HasLLCExponentsOn π univ K l m) (hc : 0 < c) :
    HasLLCExponentsOn (ENNReal.ofReal c • π) univ K l m := by
  have he : sublevelVol (ENNReal.ofReal c • π) univ K =
      fun r => c * sublevelVol π univ K r := by
    funext r
    rw [sublevelVol, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le]
    rfl
  rw [HasLLCExponentsOn, he]
  exact IsTheta.const_mul_left hc.ne' h

/-- Give the specified state mass p, keeping the remaining prior
as a separately normalized probability measure. -/
def spikeSlab (x : W) (p : unitInterval) (σ : ProbabilityMeasure W) : ProbabilityMeasure W :=
  populationMix ⟨Measure.dirac x, inferInstance⟩ σ p.property.1
    (sub_nonneg.mpr p.property.2) (add_sub_cancel _ _)

variable {σ : ProbabilityMeasure W}

theorem spikeSlab_mass (h : (σ : Measure W) {x} = 0) (p : unitInterval) :
    (spikeSlab x p σ : Measure W).real {x} = p.val := by
  change (ENNReal.ofReal p.val • Measure.dirac x +
    ENNReal.ofReal (1 - p.val) • (σ : Measure W) : Measure W).real {x} = _
  rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, h, mul_zero, add_zero, Measure.dirac_apply_of_mem (mem_singleton _),
    mul_one, ENNReal.toReal_ofReal p.property.1]

theorem spikeSlab_weight (hg : Measurable g) (hg₀ : g x = 0) (p : unitInterval)
    (σ : ProbabilityMeasure W) :
    weightedPrior (spikeSlab x p σ : Measure W) g =
      ENNReal.ofReal (1 - p.val) • weightedPrior (σ : Measure W) g := by
  change weightedPrior (ENNReal.ofReal p.val • Measure.dirac x +
    ENNReal.ofReal (1 - p.val) • (σ : Measure W)) g = _
  rw [weightedPrior, withDensity_add_measure, withDensity_smul_measure,
    dirac_withDensity' hg.ennreal_ofReal, hg₀, ENNReal.ofReal_zero, zero_smul,
    smul_zero, zero_add, withDensity_smul_measure]
  rfl

theorem spikeSlab_volume (hp : p.val < 1) (hg : Measurable g) (hg₀ : g x = 0)
    (hK : Measurable K) (hn : ∀ w, 0 ≤ K w) (hl : 0 < l)
    (hv : HasLLCExponentsOn (σ : Measure W) univ K l m)
    (hc : 0 < c) (hr : 0 ≤ r) (he : ∀ᵐ w ∂(σ : Measure W), g w = c * K w ^ r) :
    HasLLCExponentsOn (weightedPrior (spikeSlab x p σ : Measure W) g) univ K (l + r) m := by
  rw [spikeSlab_weight hg hg₀]
  apply volume_smul _ (sub_pos.mpr hp)
  have hh : weightedPrior (σ : Measure W) g =
      ENNReal.ofReal c • weightedPrior (σ : Measure W) (fun w => K w ^ r) := by
    rw [weightedPrior, weightedPrior, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_congr_ae
    filter_upwards [he] with w hw
    rw [hw, ENNReal.ofReal_mul hc.le]
    rfl
  rw [hh]
  exact volume_smul (weightedPrior_loss_power hv hl MeasurableSet.univ (measure_ne_top _ _)
    hK (fun w _ => hn w) hr) hc

end Rati.SLT.LawFamily
