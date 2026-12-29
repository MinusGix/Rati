/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionRates

/-! # Optimal regret for priors with a common distribution of the mean

The loss on each path is a power of the mean gap. This controls
the moving boundary for every radius distribution with positive
power exponent, including logarithmic corrections.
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
variable {p z t : unitInterval} {δ : ℝ}
variable {l q κ : ℝ}
open ConfidenceRadius
variable {σ : ProbabilityMeasure unitInterval} {ℓ θ : ℝ}

theorem equalMean_cost (p z : unitInterval) (σ : ProbabilityMeasure unitInterval) :
    ∀ᵐ μ ∂(equalMeanPrior p σ z : Measure Population),
      unitLoss true μ = 4 / 2 ^ (1 + z.val) * meanGap μ ^ (1 + z.val) := by
  change ∀ᵐ μ ∂(ENNReal.ofReal p.val • Measure.dirac (point high) +
    ENNReal.ofReal (1 - p.val) • (equalMeanSlab σ z : Measure Population)),
      unitLoss true μ = 4 / 2 ^ (1 + z.val) * meanGap μ ^ (1 + z.val)
  rw [ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · have hz := z.property.1
    rw [ae_dirac_eq, eventually_pure]
    simp [unitLoss_point, meanGap, point_moment, high, sign, zero_rpow (by positivity :
      (1 : ℝ) + z.val ≠ 0)]
  rw [equalMeanSlab, ProbabilityMeasure.toMeasure_map]
  have hg : Measurable (unitLoss true) := prediction.costly_continuous.measurable
  apply (ae_map_iff (continuous_equalMeanPath z).measurable.aemeasurable
    (measurableSet_eq_fun hg (measurable_const.mul
      (continuous_meanGap.measurable.pow_const _)))).mpr
  filter_upwards with u
  simp only [Pi.mul_apply]
  rw [cost_path, meanGap_path, mul_rpow zero_le_two u.property.1, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

def equalMeanProfile (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) (hc : Tendsto C atTop atTop)
    (hσ : RadiusVolume σ ℓ θ) (hℓ : 0 < ℓ)
    (h : Tendsto (predictionScale S C (ℓ + (1 + z.val)) θ) atTop (𝓝 0))
    (ha : 0 < a) (hC : ∀ᶠ n in atTop, a * S.exposure n ^ ((1 + z.val) / 2) ≤ C n) :
    RiskProfile prediction meanGap (fun n => √(S.exposure n)) where
  prior := equalMeanPrior p σ z
  price := C
  power := ℓ + (1 + z.val)
  index := θ
  atom := by
    change 0 < (equalMeanPrior p σ z : Measure Population).real {point high}
    rw [equalMeanPrior_mass hσ hℓ]
    exact hp.1
  positive := by have := z.property.1; positivity
  volume := equalMean_volume hσ hℓ hp.2 z
  grows := hc
  learns := h
  boundary := by
    have hz := z.property.1
    refine prediction.boundary_negligible (by positivity : 0 < (1 : ℝ) + z.val)
      (lt_add_of_pos_left _ hℓ) (by positivity : 0 < (4 : ℝ) / 2 ^ (1 + z.val))
      continuous_meanGap.measurable meanGap_nonneg ?_ (equalMean_volume hσ hℓ hp.2 z)
      (tendsto_sqrt_atTop.comp hs.exposure) hc h ha ?_
    · filter_upwards [equalMean_cost p z σ] with μ hμ using hμ.ge
    filter_upwards [hC] with n hn
    rwa [sqrt_eq_rpow, ← rpow_mul (S.exposure_nonneg n),
      show 1 / 2 * (1 + z.val) = (1 + z.val) / 2 by ring]

theorem equalMean_rate (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) (hc : Tendsto C atTop atTop)
    (hσ : RadiusVolume σ ℓ θ) (hℓ : 0 < ℓ)
    (h : Tendsto (predictionScale S C (ℓ + (1 + z.val)) θ) atTop (𝓝 0))
    (ha : 0 < a) (hC : ∀ᶠ n in atTop, a * S.exposure n ^ ((1 + z.val) / 2) ≤ C n) :
    bestRisk S (equalMeanPrior p σ z) C =Θ[atTop] predictionRate S C (ℓ + (1 + z.val)) θ := by
  exact (equalMeanProfile hs hp hc hσ hℓ h ha hC).own_rate (prediction_tests hi hs)

theorem equalMean_rate_near (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) (hc : Tendsto C atTop atTop)
    (hσ : RadiusVolume σ ℓ θ) (hℓ : 0 < ℓ)
    (h : Tendsto (predictionScale S C (ℓ + (1 + z.val)) θ) atTop (𝓝 0))
    (hC : Tendsto (fun n =>
      (S.exposure n / -log (predictionScale S C (ℓ + (1 + z.val)) θ n)) ^
        ((1 + z.val) / 2) / C n) atTop (𝓝 0)) :
    bestRisk S (equalMeanPrior p σ z) C =Θ[atTop] predictionRate S C (ℓ + (1 + z.val)) θ := by
  have hz := z.property.1
  refine prediction_rate_near hi hs hc (equalMean_volume hσ hℓ hp.2 z) ?_ h
    (by positivity : 0 < (1 : ℝ) + z.val) (lt_add_of_pos_left _ hℓ)
    (by positivity : 0 < (4 : ℝ) / 2 ^ (1 + z.val)) ?_ hC
  · rw [equalMeanPrior_mass hσ hℓ]
    exact hp.1
  filter_upwards [equalMean_cost p z σ] with μ hμ using hμ.ge

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
