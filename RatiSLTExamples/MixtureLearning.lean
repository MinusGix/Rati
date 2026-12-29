/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ShapeLaplace

/-! # Every reweighting learns at the limiting critical price

Each component gives a vanishing priced Laplace integral.
Domination only needs to hold after integration over radius.
The learning statement concerns the actual posterior decision.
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
variable {f : ℕ → ℕ} {h : unitInterval}

def bayesSign (S : Schedule) (ρ : ProbabilityMeasure Population) (C : ℕ → ℝ)
    (n : ℕ) : S.Retained n → Bool :=
  (S.pooledFamily n).posteriorAction (ρ : Measure Population) (prediction.regret (C n))

def bayesPredictor (S : Schedule) (ρ : ProbabilityMeasure Population) (C : ℕ → ℝ) :
    Predictor S := fun n y => ProbDist.dirac (bayesSign S ρ C n y)

theorem bayesPredictor_risk (S : Schedule) (ρ : ProbabilityMeasure Population) (C : ℕ → ℝ) :
    predictionRisk S ρ C (bayesPredictor S ρ C) =
      (fun n => (S.pooledFamily n).optimalRisk (ρ : Measure Population)
        (prediction.regret (C n))) :=
  funext fun n => prediction.mixed_optimum (S.pooledFamily n) _ _

def BayesLearns (S : Schedule) (ρ : ProbabilityMeasure Population) (C : ℕ → ℝ) : Prop :=
  Tendsto (predictionRisk S ρ C (bayesPredictor S ρ C)) atTop (𝓝 0)

variable (hs : Pooled S 1) (hp : p.val < 1) (hz : z.val < 1)
include hs hp

theorem components_bound (z : unitInterval) :
    ∃ b : ℝ, ∀ᶠ n in atTop, ∀ j,
      |prediction.pricedLaplace (components p z j : Measure Population)
        (criticalPrice S z) (fun n => √(S.exposure n)) meanGap 1 n| ≤ b := by
  obtain ⟨b, _, hu⟩ := shapeLaplace_upper hs hp z z
  refine ⟨b, ?_⟩
  filter_upwards [hu] with n hn j
  rw [sub_self, rpow_zero, mul_one] at hn
  change |shapeLaplace S p z (boundaryExponent z j) n| ≤ b
  rw [abs_of_nonneg (shapeLaplace_nonneg _ _ _ _ _)]
  have hz' : z.val ≤ (boundaryExponent z j).val := le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr z.property.2) (by positivity))
  exact (damped_shape_mono p uniformWeight hz' (criticalPrice_nonneg S z n) _ _).trans hn

include hz
theorem components_limit (j : ℕ) :
    Tendsto (prediction.pricedLaplace (components p z j : Measure Population)
      (criticalPrice S z) (fun n => √(S.exposure n)) meanGap 1) atTop (𝓝 0) :=
  shapeLaplace_limit hs hp (exponent_above hz j)

variable (hi : BoundedInfo S)
include hi

theorem reference_learns : BayesLearns S (referencePrior p z) (criticalPrice S z) := by
  unfold BayesLearns
  rw [bayesPredictor_risk]
  have he := hi.endpoint_scale hs
  exact prediction.optimal_of_laplace he one_pos (criticalPrice_tendsto hs z)
    (prediction.geometric_laplace he.measurable he.nonneg he.grows one_pos
      (components_limit hs hp hz) (components_bound hs hp z))

theorem nearby_learns (f : ℕ → ℕ) (h : unitInterval) :
    BayesLearns S (nearbyPrior p z f h) (criticalPrice S z) := by
  unfold BayesLearns
  rw [bayesPredictor_risk]
  have he := hi.endpoint_scale hs
  exact prediction.optimal_of_laplace he one_pos (criticalPrice_tendsto hs z)
    (prediction.reweighted_laplace he.measurable he.nonneg he.grows one_pos
      (components_limit hs hp hz) (components_bound hs hp z) f h)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
