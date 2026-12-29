/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EqualMeanPaths
import RatiSLT.SlabOrder

/-! # Priors with a common law of the population mean

The radial variable u is half the mean displacement. The
same mixing law for u can support many different behaviors
of the prediction cost near the endpoint.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {a u : unitInterval}
open SingularLearningTheory
variable {σ : ProbabilityMeasure unitInterval} {ℓ θ : ℝ} {p : unitInterval}

def RadiusVolume (σ : ProbabilityMeasure unitInterval) (ℓ θ : ℝ) :=
  HasLLCExponentsOn (σ : Measure unitInterval) univ (fun u => u.val) ℓ θ

def equalMeanSlab (σ : ProbabilityMeasure unitInterval) (a : unitInterval) :=
  σ.map (equalMeanPath a)

def equalMeanPrior (p : unitInterval) (σ : ProbabilityMeasure unitInterval) (a : unitInterval) :=
  spikeSlab (point high) p (equalMeanSlab σ a)

theorem equalMeanSlab_volume (hσ : RadiusVolume σ ℓ θ) (a : unitInterval) :
    HasLLCExponentsOn (equalMeanSlab σ a : Measure Population) univ meanGap ℓ θ := by
  refine volume_map (continuous_equalMeanPath a).measurable continuous_meanGap.measurable ?_
  rw [show meanGap ∘ equalMeanPath a = fun u => 2 * u.val from funext (meanGap_path a)]
  exact HasLLCExponentsOn.mul_unit hσ (fun w _ => w.property.1)
    zero_lt_two zero_lt_two (u := fun _ => 2) (fun _ _ => ⟨le_rfl, le_rfl⟩)

theorem equalMeanPrior_mass (hσ : RadiusVolume σ ℓ θ) (hℓ : 0 < ℓ)
    (p a : unitInterval) :
    (equalMeanPrior p σ a : Measure Population).real {point high} = p.val := by
  apply spikeSlab_mass
  exact volume_no_atom (equalMeanSlab_volume hσ a) hℓ
    (by simp [meanGap, point_moment, high])

theorem equalMeanPrior_law (p : unitInterval) (σ : ProbabilityMeasure unitInterval)
    (a b : unitInterval) :
    (equalMeanPrior p σ a : Measure Population).map (moment 1) =
      (equalMeanPrior p σ b : Measure Population).map (moment 1) := by
  have hs : (equalMeanSlab σ a : Measure Population).map (moment 1) =
      (equalMeanSlab σ b : Measure Population).map (moment 1) := by
    rw [equalMeanSlab, equalMeanSlab, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_moment _).measurable (continuous_equalMeanPath a).measurable,
      Measure.map_map (continuous_moment _).measurable (continuous_equalMeanPath b).measurable]
    simp only [Function.comp_def, moment_path]
  let z := ENNReal.ofReal p.val • Measure.dirac (point high)
  let c := ENNReal.ofReal (1 - p.val)
  change (z + c • (equalMeanSlab σ a : Measure Population)).map (moment 1) =
    (z + c • (equalMeanSlab σ b : Measure Population)).map (moment 1)
  rw [Measure.map_add _ _ (continuous_moment _).measurable,
    Measure.map_add _ _ (continuous_moment _).measurable,
    Measure.map_smul c (continuous_moment _).measurable.aemeasurable,
    Measure.map_smul c (continuous_moment _).measurable.aemeasurable, hs]

theorem uniformWeight_volume : RadiusVolume uniformWeight 1 1 := by
  rw [RadiusVolume, HasLLCExponentsOn]
  refine (Asymptotics.isTheta_rfl.trans_eventuallyEq ?_).symm
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  let u : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
  change llcScale 1 1 t = sublevelVol (volume : Measure unitInterval) univ (fun x => x.val) t
  rw [sublevelVol, univ_inter, show {x : unitInterval | x.val ≤ t} = Iic u from rfl,
    unitInterval.volume_Iic, ENNReal.toReal_ofReal ht.1.le]
  simp [llcScale]

end Rati.SLT.DiscountProbe.FreshPanel
