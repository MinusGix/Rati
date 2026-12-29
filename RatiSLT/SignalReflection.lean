/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AvailableMoments

/-! # The observable part of a population from one sign per person

The one-action law depends only on averages of odd functions. A
pair of mixtures with reflected signals preserves all differences
of odd moments while canceling every difference of even moments.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

def reflectSignal (x : Signal) : Signal :=
  ⟨-x.val, abs_le.mp (by rw [abs_neg]; exact signal_bound x)⟩

theorem continuous_reflectSignal : Continuous reflectSignal :=
  continuous_subtype_val.neg.subtype_mk _

/-- Average the first population with the reflection of the second. -/
def oddMix (μ ν : Population) := HistoryModel.halfMix μ (ν.map reflectSignal)

theorem oddMix_mean {f : Signal → ℝ} (hf : Continuous f) (μ ν : Population) :
    populationMean f (oddMix μ ν) =
      (populationMean f μ + populationMean (f ∘ reflectSignal) ν) / 2 := by
  have hi (ρ : Population) : Integrable f (ρ : Measure Signal) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ w, f w ∂((2 : ℝ≥0∞)⁻¹ •
    ((μ : Measure Signal) + ((ν.map reflectSignal : Population) : Measure Signal)))) = _
  rw [integral_smul_measure, integral_add_measure (hi μ) (hi (ν.map reflectSignal)),
    ProbabilityMeasure.toMeasure_map, integral_map_of_stronglyMeasurable
      continuous_reflectSignal.measurable hf.stronglyMeasurable]
  simp [populationMean, div_eq_mul_inv, mul_comm]

theorem oddMix_moment (μ ν : Population) (j : ℕ) :
    moment j (oddMix μ ν) = (moment j μ + (-1)^j * moment j ν) / 2 := by
  rw [moment, oddMix_mean (continuous_power _)]
  have he : power j ∘ reflectSignal = fun x => (-1 : ℝ)^j * power j x := by
    ext x
    simp [power, reflectSignal, ← mul_pow]
  rw [he]
  simp only [populationMean, integral_const_mul]

theorem oddMix_odd (hj : Odd j) (μ ν : Population) :
    moment j (oddMix μ ν) - moment j (oddMix ν μ) = moment j μ - moment j ν := by
  rw [oddMix_moment, oddMix_moment, hj.neg_one_pow]
  ring

theorem oddMix_even (hj : Even j) (μ ν : Population) :
    moment j (oddMix μ ν) = moment j (oddMix ν μ) := by
  rw [oddMix_moment, oddMix_moment, hj.neg_one_pow]
  ring

theorem oddMix_link (d : ℝ) (μ ν : Population) :
    linkedMoment d 1 (oddMix μ ν) - linkedMoment d 1 (oddMix ν μ) =
      linkedMoment d 1 μ - linkedMoment d 1 ν := by
  let f (x : Signal) := tanh (d * x.val)
  have ht : Continuous tanh :=
    continuous_iff_continuousAt.mpr fun x => (link_analytic x).continuousAt
  have hc : Continuous f := ht.comp (continuous_const.mul continuous_subtype_val)
  have he (ρ : Population) : linkedMoment d 1 ρ = populationMean f ρ := by
    simp only [linkedMoment, pow_one, populationMean, f]
  have hr (ρ : Population) : populationMean (f ∘ reflectSignal) ρ = -populationMean f ρ := by
    simp [populationMean, f, reflectSignal, tanh_neg, integral_neg]
  rw [he, he, he, he, oddMix_mean hc, oddMix_mean hc, hr, hr]
  ring

def MatchOddBelow (k : ℕ) (μ ν : Population) : Prop :=
  ∀ j < k, Odd j → moment j μ = moment j ν

theorem MatchOddBelow.mixed (h : MatchOddBelow k μ ν) :
    MatchBelow k (oddMix μ ν) (oddMix ν μ) := by
  intro j hj
  rcases Nat.even_or_odd j with he | ho
  · exact oddMix_even he _ _
  exact sub_eq_zero.mp ((oddMix_odd ho μ ν).trans (sub_eq_zero.mpr (h j hj ho)))

theorem odd_link_eq (h : ∀ j, Odd j → moment j μ = moment j ν) (d : ℝ) :
    linkedMoment d 1 μ = linkedMoment d 1 ν := by
  have he : oddMix μ ν = oddMix ν μ := by
    apply population_ext
    intro j
    exact MatchOddBelow.mixed (k := j+1) (fun l _ => h l) j (Nat.lt_succ_self j)
  rw [← sub_eq_zero, ← oddMix_link, he, sub_self]

end Rati.SLT.DiscountProbe.FreshPanel
