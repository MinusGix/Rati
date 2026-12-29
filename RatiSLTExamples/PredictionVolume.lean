/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.OwnPriceRisk
import RatiSLT.EndpointResolution

/-! # Prediction at the price dictated by the prior

The learning coefficient uses the first-moment discrepancy
and the measure weighted by the squared prediction loss. Read
risk as a fraction of the no-data regret at the very same prior.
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

/-- Scale of posterior prediction loss before multiplying by price. -/
def weightedScale (S : Schedule) (l q : ℝ) (n : ℕ) :=
  laplaceScale l q √(S.exposure n)

def PredictionVolume (ρ : ProbabilityMeasure Population) (l q : ℝ) :=
  HasLLCExponentsOn (weightedPrior (ρ : Measure Population) (unitLoss true)) univ meanGap l q

theorem own_relative_eq (S : Schedule) (ρ : ProbabilityMeasure Population)
    (n : ℕ) (hc : 0 < c) :
    ownRelative S ρ n c =
      (S.pooledFamily n).optimalRisk (ρ : Measure Population) (prediction.regret c) /
      (S.pooledFamily 0).optimalRisk (ρ : Measure Population) (prediction.regret c) := by
  rw [ownRelative, prior_relative_eq, prior_relative_eq,
    div_div_div_cancel_right₀ (baseline_pos hc).ne']

variable (hi : BoundedInfo S) (hs : Pooled S 1) (hc : Tendsto C atTop atTop)
    (hp : (ρ : Measure Population).real {point high} ∈ Ioo (0 : ℝ) 1)
    (hv : PredictionVolume ρ l q) (hl : 0 < l)
include hi hs hc hp hv hl

theorem volume_learning :
    Tendsto (fun n => ownRelative S ρ n (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => C n * weightedScale S l q n) atTop (𝓝 0) := by
  rw [own_limit S ρ hc hp, mul_zero,
    show clippedPrice S ρ C = _ from funext (clippedPrice_eq S ρ C)]
  exact (prediction.price_scale (hi.endpoint_scale hs) hp.1 hv hl hc).clipped_zero
    (prediction.posteriorCost_nonneg S.pooledFamily _ hc) prediction.safe_pos

theorem volume_saturation :
    Tendsto (fun n => ownRelative S ρ n (C n)) atTop (𝓝 1) ↔
      Tendsto (fun n => C n * weightedScale S l q n) atTop atTop := by
  rw [own_limit S ρ hc hp, mul_one,
    show clippedPrice S ρ C = _ from funext (clippedPrice_eq S ρ C), ← prediction_stake]
  exact (prediction.price_scale (hi.endpoint_scale hs) hp.1 hv hl hc).clipped_cap
    (prediction.price_small_values (hi.endpoint_scale hs) hp.1 hv hl hc)
    (prediction.posteriorCost_nonneg S.pooledFamily _ hc) prediction.safe_pos

theorem volume_interior (ha : 0 < a) (hb : 0 < b) :
    ∃ d > (0 : ℝ), ∀ᶠ n in atTop, C n * weightedScale S l q n ∈ Icc a b →
      ownRelative S ρ n (C n) ∈ Icc d (1 - d) := by
  obtain ⟨d, hd, hu⟩ := prediction.weighted_interior (hi.endpoint_scale hs) hp.1 hv hl hc ha hb
  let A := (ρ : Measure Population).real {point high} * prediction.safe prediction.endpoint
  have hA : 0 < A := mul_pos hp.1 prediction.safe_pos
  let R (n : ℕ) := (S.pooledFamily 0).optimalRisk (ρ : Measure Population) (prediction.regret (C n))
  have he (μ : Population) : S.pooled 0 μ = S.pooled 0 prediction.endpoint := by
    ext w
    simp [Schedule.pooled, accumulated, ProbDist.pi_apply]
  have ht : Tendsto R atTop (𝓝 A) :=
    prediction.blind_limit _ _ he hc hp.2
  refine ⟨d / 2 / (2 * A), by positivity, ?_⟩
  filter_upwards [hu, ht.eventually (lt_mem_nhds hA),
    ht.eventually (Ioo_mem_nhds (sub_lt_self A (half_pos hd)) (by linarith : A < 2 * A)),
    hc.eventually (eventually_gt_atTop 0)] with n hn hp' hh hn' h
  obtain ⟨hx, hy⟩ := hn h
  have hh' := (div_le_div_of_nonneg_left (half_pos hd).le hp' hh.2.le)
  have ht' := (le_div_iff₀ hp').mp hh'
  rw [own_relative_eq S ρ _ hn', mem_Icc, le_div_iff₀ hp', div_le_iff₀ hp']
  change _ ≤ A - d at hy
  exact ⟨ht'.trans ((half_le_self hd.le).trans hx), by
    change _ ≤ _ * R n
    linarith only [ht', hy, hh.1]⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
