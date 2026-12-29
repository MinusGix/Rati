/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MixtureLearning

/-! # A fixed reweighting defeats every rule on a list

Taking the positive sign reliably at the endpoint forces unbounded
regret under the weak limit of the components. Transfer this growth
along a common subsequence to a single reweighting.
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
variable {d₀ : Predictor S}

def ReliableAtHigh (S : Schedule) (d : Predictor S) : Prop :=
  Tendsto (fun n => (S.pooledFamily n).uptake (d n) (point high)) atTop (𝓝 1)

theorem reliable_of_learning (hp : 0 < (ρ : Measure Population).real {point high})
    (hd : Tendsto (predictionRisk S ρ C d₀) atTop (𝓝 0)) : ReliableAtHigh S d₀ :=
  prediction.uptake_of_learning S.pooledFamily _ d₀ hp hd

theorem reference_reliable (hp : 0 < p.val)
    (hd : Tendsto (predictionRisk S (referencePrior p z) C d₀) atTop (𝓝 0)) :
    ReliableAtHigh S d₀ :=
  reliable_of_learning (by rwa [reference_mass]) hd

variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
include hi hs hp

theorem limiting_explosion (z : unitInterval) (hd : ReliableAtHigh S d₀) :
    Tendsto (predictionRisk S (equalMeanPrior p uniformWeight z) (criticalPrice S z) d₀)
      atTop atTop := by
  have hz := z.property.1
  have he := hi.endpoint_scale hs
  have hc := criticalPrice_tendsto hs z
  have hu := prediction.price_penalty he.grows he.measurable (hi.endpoint_contiguous hs)
    (uniform_volume hp.2 z) (by positivity) hc (d := d₀) hd
  have h₁ := prediction.blindTail_limit (equalMeanPrior p uniformWeight z : Measure Population)
    (hc.atTop_div_const zero_lt_two)
  have h₂ : ∀ᶠ n in atTop,
      criticalPrice S z n * laplaceScale (2 + z.val) 1 √(S.exposure n) = 1 := by
    filter_upwards [priced_power hs (1 + z.val / 2) z] with n hn
    rw [sub_self, rpow_zero] at hn
    exact hn
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hu (b + 1), h₂, h₁.eventually (gt_mem_nhds zero_lt_one)] with n hn hm hk
  rw [hm, mul_one] at hn
  unfold predictionRisk
  linarith only [hn, hk]

theorem menu_explosion (z : unitInterval) (hh : 0 < h.val) (q : ℕ → Predictor S) :
    ∃ f u : ℕ → ℕ, StrictMono u ∧ ∀ k,
      (ReliableAtHigh S (q k) →
        Tendsto (predictionRisk S (nearbyPrior p z f h) (criticalPrice S z) (q k) ∘ u)
          atTop atTop) ∧
      ¬ Tendsto (predictionRisk S (nearbyPrior p z f h) (criticalPrice S z) (q k))
        atTop (𝓝 0) := by
  obtain ⟨f, u, hu, hf⟩ := prediction.mixture_explosion (P := S.pooledFamily)
    S.continuous_pooled (components_weak p z) hh (criticalPrice S z) q
  refine ⟨f, u, hu, fun k => ?_⟩
  have ha (hd : ReliableAtHigh S (q k)) := hf k (limiting_explosion hi hs hp z hd)
  refine ⟨ha, fun hq => ?_⟩
  have hr := reliable_of_learning (by rw [nearby_mass]; exact hp.1) hq
  exact not_tendsto_nhds_of_tendsto_atTop (ha hr) 0 (hq.comp hu.tendsto_atTop)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
