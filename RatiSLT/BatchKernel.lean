/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TiltedKernel

/-! # An exact comparison of population record distributions

Relative to the fair record law, the inner product of two
conditional densities is a binomial kernel. Averaging over the
two populations gives a finite weighted sum of moment products.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

def fair (m : ℕ) := (choice 0).iid m

theorem fair_pos (m : ℕ) (a : Row m) : 0 < fair m a := by
  rw [fair, ProbDist.iid_apply]
  exact Finset.prod_pos fun _ _ => choice_pos _ _

def cross (p q : ProbDist (Row m) ℝ) := ∑ a, p a * q a / fair m a

theorem refCross_zero (p q : ProbDist (Row m) ℝ) : refCross 0 p q = cross p q := rfl

theorem cross_symm (p q : ProbDist (Row m) ℝ) : cross p q = cross q p :=
  refCross_symm 0 p q

theorem cross_population (m : ℕ) (d : ℝ) (μ : Population) (q : ProbDist (Row m) ℝ) :
    cross ((records m d).population μ) q =
      ∫ x, cross ((records m d).law x) q ∂(μ : Measure Signal) :=
  refCross_population 0 m d μ q

theorem conditional_cross (m : ℕ) (d : ℝ) (x y : Signal) :
    cross ((records m d).law x) ((records m d).law y) =
      (tanh (d * x.val) * tanh (d * y.val) + 1) ^ m := by
  simpa only [refCross_zero, centerLink_zero] using conditional_refCross 0 m d x y

/-- Moment of the conditional mean of a sign. -/
def linkedMoment (d : ℝ) (j : ℕ) (μ : Population) :=
  ∫ x, tanh (d * x.val) ^ j ∂(μ : Measure Signal)

theorem centeredMoment_zero (d : ℝ) (j : ℕ) (μ : Population) :
    centeredMoment 0 d j μ = linkedMoment d j μ := by
  simp only [centeredMoment, centerLink_zero, linkedMoment]

theorem linked_integrable (d : ℝ) (j : ℕ) (μ : Population) :
    Integrable (fun x : Signal => tanh (d * x.val) ^ j) (μ : Measure Signal) := by
  simpa only [centerLink_zero] using centered_integrable 0 d j μ

theorem one_sided_cross (m : ℕ) (d : ℝ) (x : Signal) (ν : Population) :
    cross ((records m d).law x) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1), tanh (d * x.val) ^ j * linkedMoment d j ν * m.choose j := by
  simpa only [refCross_zero, centerLink_zero, centeredMoment_zero] using
    one_sided_refCross 0 m d x ν

theorem population_cross (m : ℕ) (d : ℝ) (μ ν : Population) :
    cross ((records m d).population μ) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1), linkedMoment d j μ * linkedMoment d j ν * m.choose j := by
  simpa only [refCross_zero, centeredMoment_zero] using population_refCross 0 m d μ ν

/-- A finite exact identity, with no local or large-sample
approximation. In particular the order j contribution is weighted by
the number of ways to choose j actions from one record. -/
theorem reference_expansion (m : ℕ) (d : ℝ) (μ ν : Population) :
    (fair m).referenceDistance ((records m d).population μ) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1), m.choose j * (linkedMoment d j μ - linkedMoment d j ν) ^ 2 := by
  simpa only [centeredMoment_zero, fair] using reference_expansion_at 0 m d μ ν

end Rati.SLT.DiscountProbe.FreshPanel
