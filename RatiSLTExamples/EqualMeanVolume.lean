/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionExponents
import RatiSLT.EqualMeanPriors

/-! # Every exponent between the two extremes is attainable

Vary the share of individuals whose signal is displaced.
Even the full prior distribution of the mean and the mass
of the endpoint can be held fixed.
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
variable {σ : ProbabilityMeasure unitInterval} {p : unitInterval} {ℓ θ : ℝ}

theorem cost_path (a u : unitInterval) :
    unitLoss true (equalMeanPath a u) = 4 * u.val ^ (1 + a.val) := by
  have ha : (mixtures Signal).Affine (unitLoss true) := prediction_affine
  rw [equalMeanPath, path_affine ha, unitLoss_point, unitLoss_point, movingSignal,
    rpow_add_of_nonneg u.property.1 zero_le_one a.property.1, rpow_one]
  change (1 - (movingShare a u).val) * ((1 : ℝ) - 1) ^ 2 +
    (movingShare a u).val * (1 - 2 * u.val ^ a.val - 1) ^ 2 = _
  linear_combination 4 * u.val ^ a.val * movingShare_mul a u

theorem equalMean_volume (hσ : RadiusVolume σ ℓ θ) (hℓ : 0 < ℓ)
    (hp : p.val < 1) (a : unitInterval) :
    PredictionVolume (equalMeanPrior p σ a) (ℓ + (1 + a.val)) θ := by
  have hc : 0 < (4 : ℝ) / 2 ^ (1 + a.val) := by positivity
  have hr := add_nonneg zero_le_one a.property.1
  have hg : Measurable (unitLoss true) := prediction.costly_continuous.measurable
  refine spikeSlab_volume hp hg ((unitLoss_zero _).mpr rfl) continuous_meanGap.measurable
    meanGap_nonneg hℓ (equalMeanSlab_volume hσ a) hc hr ?_
  rw [equalMeanSlab, ProbabilityMeasure.toMeasure_map]
  have hm := (continuous_equalMeanPath a).measurable
  apply (ae_map_iff hm.aemeasurable (measurableSet_eq_fun hg
    (measurable_const.mul (continuous_meanGap.measurable.pow_const _)))).mpr
  filter_upwards with u
  simp only [Pi.mul_apply]
  rw [cost_path, meanGap_path, mul_rpow zero_le_two u.property.1, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

theorem attainable_exponents (hσ : RadiusVolume σ ℓ θ) (hℓ : 0 < ℓ) (hp : p.val < 1) :
    (∃ a, PredictionVolume (equalMeanPrior p σ a) l θ) ↔
      l ∈ Icc (ℓ + 1) (ℓ + 2) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h₁, h₂⟩ := exponent_interval hp hℓ (equalMeanSlab_volume hσ a) ha
    exact ⟨h₁.elim le_of_lt (fun h => h.1.le), h₂.elim le_of_lt (fun h => h.1.le)⟩
  rintro ⟨h₁, h₂⟩
  let a : unitInterval := ⟨l - (ℓ + 1), by constructor <;> linarith⟩
  have he : ℓ + (1 + a.val) = l := by unfold a; simp; ring
  exact ⟨a, he ▸ equalMean_volume hσ hℓ hp a⟩

theorem uniform_volume (hp : p.val < 1) (a : unitInterval) :
    PredictionVolume (equalMeanPrior p uniformWeight a) (2 + a.val) 1 := by
  simpa only [← add_assoc, one_add_one_eq_two] using
    equalMean_volume uniformWeight_volume zero_lt_one hp a

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
