/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationPriors

/-! # Random perturbations of a population

Choose distinct locations outside the atoms of both populations.
The added weights are then identifiable from the perturbed
population itself. This makes it possible to put genuinely
atomless priors on two families of populations.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Population → ℝ}
variable {a : Fin k → Signal} {s t : Fin k → ℝ}

/-- The forbidden set is only countable, even if the original
populations have dense sets of atoms. -/
theorem fresh_anchors (k : ℕ) (μ ν : Population) :
    ∃ a : Fin k → Signal, Function.Injective a ∧
      (∀ j, (μ : Measure Signal) {a j} = 0) ∧ (∀ j, (ν : Measure Signal) {a j} = 0) := by
  let bad (ρ : Population) := {x | 0 < (ρ : Measure Signal) {x}}
  have hc (ρ) : (bad ρ).Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun _ _ hn => disjoint_singleton.mpr hn)
  let good := (bad μ ∪ bad ν)ᶜ
  have hg : good.Infinite := by
    intro h
    have hu : (univ : Set Signal).Countable := by
      simpa only [good, union_compl_self] using ((hc μ).union (hc ν)).union h.countable
    have hr : (ProductModel.unitInterval : Set ℝ).Countable := by
      simpa only [image_univ, Subtype.range_coe] using hu.image Subtype.val
    have hz := hr.measure_zero volume
    norm_num [ProductModel.unitInterval, Real.volume_Icc] at hz
  let e := hg.natEmbedding _
  refine ⟨fun j => (e j).val, Subtype.val_injective.comp (e.injective.comp Fin.val_injective),
    fun j => ?_, fun j => ?_⟩
  · exact not_ne_iff.mp fun hn => (e j).property (.inl (pos_iff_ne_zero.mpr hn))
  exact not_ne_iff.mp fun hn => (e j).property (.inr (pos_iff_ne_zero.mpr hn))

/-- Use the weights themselves as local coordinates. Only their
strictly positive region is used. -/
def withWeights (a : Fin k → Signal) (μ : Population) (t : Fin k → ℝ) :=
  anchored a μ (fun j => Real.log (t j))

theorem measurable_withWeights (a : Fin k → Signal) (μ : Population) :
    Measurable (withWeights a μ) :=
  (continuous_anchored a μ).measurable.comp (Measurable.of_eval fun j =>
    (measurable_pi_apply j).log)

theorem continuousAt_withWeights (a : Fin k → Signal) (μ : Population) (hs : ∀ j, 0 < s j) :
    ContinuousAt (withWeights a μ) s :=
  (continuous_anchored a μ).continuousAt.comp (continuousAt_pi.mpr fun j =>
    (continuous_apply j).continuousAt.log (hs j).ne')

private theorem anchorShare (ha : Function.Injective a)
    (hz : ∀ j, (μ : Measure Signal) {a j} = 0) (s : Fin k → ℝ) (j : Fin k) :
    populationMean (({a j} : Set Signal).indicator (1 : Signal → ℝ)) (anchored a μ s) =
      (anchorMass s)⁻¹ * Real.exp (s j) := by
  have hi : Integrable (({a j} : Set Signal).indicator (1 : Signal → ℝ)) (μ : Measure Signal) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)
  rw [populationMean_anchored a μ s hi, populationMean, integral_indicator_one
    (measurableSet_singleton _),
    measureReal_def, hz, ENNReal.toReal_zero, zero_add, Finset.sum_eq_single j]
  · simp
  · exact fun i _ h => by simp [ha.ne h]
  simp

theorem anchored_injective (ha : Function.Injective a)
    (hz : ∀ j, (μ : Measure Signal) {a j} = 0) : Function.Injective (anchored a μ) := by
  intro s t he
  have hx (j) : (anchorMass s)⁻¹ * Real.exp (s j) = (anchorMass t)⁻¹ * Real.exp (t j) := by
    rw [← anchorShare ha hz, ← anchorShare ha hz, he]
  have hsum (u : Fin k → ℝ) : ∑ j, (anchorMass u)⁻¹ * Real.exp (u j) = 1 - (anchorMass u)⁻¹ := by
    rw [← Finset.mul_sum, eq_sub_iff_add_eq]
    have h := inv_mul_cancel₀ (anchorMass_pos u).ne'
    rw [show (anchorMass u)⁻¹ * anchorMass u =
      (anchorMass u)⁻¹ * (1 + ∑ j, Real.exp (u j)) from rfl, mul_add, mul_one] at h
    rwa [add_comm]
  have hm : (anchorMass s)⁻¹ = (anchorMass t)⁻¹ := by
    have h := hsum s
    simp_rw [hx, hsum] at h
    linarith
  funext j
  apply Real.exp_injective
  exact mul_left_cancel₀ (inv_ne_zero (anchorMass_pos s).ne') ((hx j).trans (by rw [hm]))

theorem withWeights_injOn (ha : Function.Injective a)
    (hz : ∀ j, (μ : Measure Signal) {a j} = 0) :
    InjOn (withWeights a μ) {s | ∀ j, 0 < s j} := by
  intro s hs t ht he
  have h := anchored_injective ha hz he
  funext j
  exact (Real.exp_log (hs j)).symm.trans
    ((congrArg Real.exp (congrFun h j)).trans (Real.exp_log (ht j)))

end Rati.SLT.DiscountProbe.FreshPanel
