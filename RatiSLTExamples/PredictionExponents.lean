/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionVolume
import RatiSLT.SlabOrder
import RatiSLT.DeviationBounds

/-! # The range of possible prediction exponents

The squared loss of predicting the upper endpoint lies
between the squared mean displacement and twice the mean
displacement. These bounds give sharp restrictions on the
power and logarithmic exponents of the weighted volume.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {ρ : ProbabilityMeasure Population}
open SingularLearningTheory Real
variable {l q : ℝ}
variable {σ : ProbabilityMeasure Population} {p : unitInterval} {ℓ θ : ℝ}

theorem costly_range (μ : Population) :
    unitLoss true μ ∈ Icc (meanGap μ ^ 2) (2 * meanGap μ) := by
  have h := (variance_mem μ).1
  unfold dispersion at h
  norm_num [unitLoss_moments, sign, meanGap]
  constructor <;> linarith only [h, (moment_two_mem μ).2]

theorem exponent_interval (hp : p.val < 1) (hℓ : 0 < ℓ)
    (hσ : HasLLCExponentsOn (σ : Measure Population) univ meanGap ℓ θ)
    (hv : PredictionVolume (spikeSlab (point high) p σ) l q) :
    (ℓ + 1 < l ∨ ℓ + 1 = l ∧ q ≤ θ) ∧ (l < ℓ + 2 ∨ l = ℓ + 2 ∧ θ ≤ q) := by
  have ht : meanGap (point high) = 0 := by simp [meanGap, point_moment, high]
  have h₁ : HasLLCExponentsOn (weightedPrior (spikeSlab (point high) p σ : Measure Population)
      (fun μ => 2 * meanGap μ)) univ meanGap (ℓ + 1) θ :=
    spikeSlab_volume hp (measurable_const.mul continuous_meanGap.measurable) (by rw [ht, mul_zero])
      continuous_meanGap.measurable meanGap_nonneg hℓ hσ zero_lt_two zero_le_one
      (.of_forall fun μ => by rw [rpow_one])
  have h₂ : HasLLCExponentsOn (weightedPrior (spikeSlab (point high) p σ : Measure Population)
      (fun μ => meanGap μ ^ 2)) univ meanGap (ℓ + 2) θ :=
    spikeSlab_volume hp (continuous_meanGap.pow 2).measurable (by rw [ht]; norm_num)
      continuous_meanGap.measurable meanGap_nonneg hℓ hσ zero_lt_one zero_le_two
      (.of_forall fun μ => by rw [one_mul, rpow_two])
  exact ⟨weighted_order (.of_continuous (continuous_const.mul continuous_meanGap))
    continuous_meanGap.measurable hv h₁ (fun μ => (costly_range μ).2),
    weighted_order (.of_continuous prediction.costly_continuous) continuous_meanGap.measurable
      h₂ hv (fun μ => (costly_range μ).1)⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
