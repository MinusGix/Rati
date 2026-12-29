/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskProfile
import RatiSLT.BoundaryTail
import RatiSLTExamples.PredictionConfidence

/-! # Subcritical regret in sign prediction

For an arbitrary prior with a weighted power-log volume, a
positive endpoint atom and a sufficiently small boundary tail,
the Bayes risk has a logarithmic correction to the priced volume.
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

def predictionScale (S : Schedule) (C : ℕ → ℝ) (l q : ℝ) : ℕ → ℝ :=
  priced C (fun n => √(S.exposure n)) l q

def predictionRate (S : Schedule) (C : ℕ → ℝ) (l q : ℝ) : ℕ → ℝ :=
  rate C (fun n => √(S.exposure n)) l q

def bestRisk (S : Schedule) (ρ : ProbabilityMeasure Population) (C : ℕ → ℝ) (n : ℕ) :=
  (S.pooledFamily n).optimalRisk (ρ : Measure Population) (prediction.regret (C n))

theorem prediction_tests (hi : BoundedInfo S) (hs : Pooled S 1) :
    ModerateTests S.pooledFamily (point high) meanGap (fun n => √(S.exposure n)) := by
  have ht : Tendsto (fun n => √(S.exposure n)) atTop atTop := tendsto_sqrt_atTop.comp hs.exposure
  refine ⟨ht, fun {U} hu c ha => ?_⟩
  refine hi.confidence_scale (hu.grows.const_mul_atTop ha)
    (resolution_grows ht hu.grows hu.slow ha) ?_
  filter_upwards [hu.grows.eventually (eventually_gt_atTop 0)] with n hn
  rw [resolution, div_pow, sq_sqrt (mul_nonneg ha.le hn.le),
    mul_div_cancel₀ _ (mul_pos ha hn).ne']
  exact (sq_sqrt (S.exposure_nonneg n)).symm

theorem confidence_at_budget (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : Tendsto C atTop atTop) (hl : 0 < l)
    (h : Tendsto (predictionScale S C l q) atTop (𝓝 0)) (c : ℝ) (ha : 0 < c) :
    let T := fun n => √(S.exposure n)
    let U := budget C T l q
    ConfidenceScale S.pooledFamily (point high) meanGap (fun n => c * U n)
      (resolution T U c) := by
  intro T U
  have ht : Tendsto T atTop atTop := tendsto_sqrt_atTop.comp hs.exposure
  exact (prediction_tests hi hs).scale
    ⟨budget_grows ht hc h, log_budget ht hc h hl⟩ c ha

theorem prediction_rate (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : Tendsto C atTop atTop) (hl : 0 < l) (hv : PredictionVolume ρ l q)
    (hp : 0 < (ρ : Measure Population).real {point high})
    (h : Tendsto (predictionScale S C l q) atTop (𝓝 0))
    (ht : (fun n => prediction.blindTail (ρ : Measure Population) (C n / 2))
      =o[atTop] predictionRate S C l q) :
    bestRisk S ρ C =Θ[atTop] predictionRate S C l q :=
  prediction.optimal_rate (P := S.pooledFamily) (tendsto_sqrt_atTop.comp hs.exposure)
    hc hl h hv (confidence_at_budget hi hs hc hl h) hp ht

theorem prediction_rate_of_power (hi : BoundedInfo S) (hs : Pooled S 1) (hc : Tendsto C atTop atTop)
    (hv : PredictionVolume ρ l q) (hp : 0 < (ρ : Measure Population).real {point high})
    (h : Tendsto (predictionScale S C l q) atTop (𝓝 0))
    (hr : 0 < r) (hrl : r < l) (hg : 0 < b)
    (hb : ∀ᵐ μ ∂(ρ : Measure Population), b * meanGap μ ^ r ≤ unitLoss true μ)
    (ha : 0 < a) (hC : ∀ᶠ n in atTop, a * (√(S.exposure n)) ^ r ≤ C n) :
    bestRisk S ρ C =Θ[atTop] predictionRate S C l q :=
  prediction_rate hi hs hc (hr.trans hrl) hv hp h
    (prediction.boundary_negligible hr hrl hg continuous_meanGap.measurable meanGap_nonneg
      hb hv (tendsto_sqrt_atTop.comp hs.exposure) hc h ha hC)

theorem prediction_rate_quadratic (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : Tendsto C atTop atTop) (hl : 2 < l) (hv : PredictionVolume ρ l q)
    (hp : 0 < (ρ : Measure Population).real {point high})
    (h : Tendsto (predictionScale S C l q) atTop (𝓝 0))
    (ha : 0 < a) (hC : ∀ᶠ n in atTop, a * S.exposure n ≤ C n) :
    bestRisk S ρ C =Θ[atTop] predictionRate S C l q := by
  refine prediction_rate_of_power hi hs hc hv hp h zero_lt_two hl zero_lt_one ?_ ha ?_
  · filter_upwards with μ
    rw [one_mul, Real.rpow_two]
    exact (costly_range μ).1
  filter_upwards [hC] with n hn
  rwa [Real.rpow_two, sq_sqrt (S.exposure_nonneg n)]

/-- A price may be below the power threshold by a logarithmic factor
provided it clears the boundary at the larger testing radius. -/
theorem prediction_rate_near (hi : BoundedInfo S) (hs : Pooled S 1) (hc : Tendsto C atTop atTop)
    (hv : PredictionVolume ρ l q) (hp : 0 < (ρ : Measure Population).real {point high})
    (h : Tendsto (predictionScale S C l q) atTop (𝓝 0))
    (hr : 0 < r) (hrl : r < l) (hg : 0 < b)
    (hb : ∀ᵐ μ ∂(ρ : Measure Population), b * meanGap μ ^ r ≤ unitLoss true μ)
    (hC : Tendsto (fun n => (S.exposure n / -log (predictionScale S C l q n)) ^ (r / 2)
      / C n) atTop (𝓝 0)) :
    bestRisk S ρ C =Θ[atTop] predictionRate S C l q := by
  have ht := tendsto_sqrt_atTop.comp hs.exposure
  refine prediction_rate hi hs hc (hr.trans hrl) hv hp h
    (prediction.boundary_negligible_at hr hrl hg continuous_meanGap.measurable meanGap_nonneg
      hb hv ht hc h ?_)
  refine hC.congr' ?_
  filter_upwards [(budget_grows ht hc (l := l) (m := q) h).eventually
    (eventually_ge_atTop 0)] with n hn
  simp only [predictionScale, resolution, budget, one_mul]
  rw [← sqrt_div (S.exposure_nonneg n), sqrt_eq_rpow, ← rpow_mul ?_,
    show 1 / 2 * r = r / 2 by ring]
  exact div_nonneg (S.exposure_nonneg n) hn

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
