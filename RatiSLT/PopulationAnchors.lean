/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationMean

/-! # Varying a population by adding finitely many atoms

Use log weights so that every parameter is interior and so that
all original populations are limits of perturbed populations.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open MeasureTheory Filter Real
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {k : ℕ}

def anchorMass (s : Fin k → ℝ) : ℝ := 1 + ∑ j, exp (s j)

theorem anchorMass_pos (s : Fin k → ℝ) : 0 < anchorMass s := by
  unfold anchorMass
  positivity

def anchored (a : Fin k → W) (μ : ProbabilityMeasure W) (s : Fin k → ℝ) :
    ProbabilityMeasure W :=
  ⟨ENNReal.ofReal (anchorMass s)⁻¹ • ((μ : Measure W) +
    ∑ j, ENNReal.ofReal (exp (s j)) • Measure.dirac (a j)), ⟨by
    have he : ENNReal.ofReal (anchorMass s) = 1 + ∑ j, ENNReal.ofReal (exp (s j)) := by
      rw [anchorMass, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le]
    simp only [smul_apply, smul_eq_mul, add_apply, sum_apply, measure_univ,
      mul_one]
    rw [← he, ← ENNReal.ofReal_mul (inv_pos.mpr (anchorMass_pos s)).le,
      inv_mul_cancel₀ (anchorMass_pos s).ne', ENNReal.ofReal_one]⟩⟩

variable [MeasurableSingletonClass W]

theorem populationMean_anchored (a : Fin k → W) (μ : ProbabilityMeasure W) (s : Fin k → ℝ)
    {g : W → ℝ} (hg : Integrable g (μ : Measure W)) :
    populationMean g (anchored a μ s) =
      (anchorMass s)⁻¹ * (populationMean g μ + ∑ j, g (a j) * exp (s j)) := by
  let M := fun j => ENNReal.ofReal (exp (s j)) • Measure.dirac (a j)
  have hi (j : Fin k) (_ : j ∈ Finset.univ) : Integrable g (M j) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ w, g w ∂(ENNReal.ofReal (anchorMass s)⁻¹ •
    ((μ : Measure W) + ∑ j, M j))) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr (anchorMass_pos s)).le,
    smul_eq_mul, integral_add_measure hg (integrable_finsetSum_measure.mpr hi),
    integral_finsetSum_measure hi]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by
    unfold M
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, mul_comm]

variable [TopologicalSpace W] [OpensMeasurableSpace W]

theorem continuous_anchored (a : Fin k → W) (μ : ProbabilityMeasure W) :
    Continuous (anchored a μ) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  change Continuous fun s => populationMean f (anchored a μ s)
  simp_rw [populationMean_anchored _ _ _ (f.integrable _)]
  have h : Continuous (anchorMass (k := k)) := by
    unfold anchorMass
    fun_prop
  apply (h.inv₀ fun s => (anchorMass_pos s).ne').mul
  fun_prop

theorem anchored_tendsto (a : Fin k → W) (μ : ProbabilityMeasure W) :
    Tendsto (fun r : ℝ => anchored a μ (fun _ => r)) atBot (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  change Tendsto (fun r => populationMean f (anchored a μ (fun _ => r))) atBot
    (𝓝 (populationMean f μ))
  simp_rw [populationMean_anchored _ _ _ (f.integrable _)]
  have h : Tendsto (fun r : ℝ => anchorMass (fun _ : Fin k => r)) atBot (𝓝 1) := by
    simpa [anchorMass] using (tendsto_exp_atBot.const_mul (k : ℝ)).const_add 1
  have ht := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ =>
    tendsto_exp_atBot.const_mul (f (a j))
  simpa only [mul_zero, Finset.sum_const_zero, add_zero, inv_one, one_mul] using
    (h.inv₀ one_ne_zero).mul (ht.const_add (populationMean f μ))

end Rati.SLT.LawFamily
