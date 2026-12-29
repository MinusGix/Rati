/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FlatReward
import RatiSLTExamples.UnstablePriors

/-! # A diffuse prior with a sharp threshold for signed decisions

One perturbation works for every power exponent and every true
signal. The convergence criterion is simultaneous over all continuous
payoffs. For the immediate reward we also obtain the exact set of
prices crossed with positive margins.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Filter Set ProductModel ProductModel.Edge SignRule
open scoped ENNReal Topology

variable {μ : Measure ℝ} {u r a b c ε t : ℝ} {g : ℝ → ℝ}
  {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {W : ℕ → ℝ → ℝ}
open Rati.Learning
variable {α : ℝ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def EndpointChoices (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (ν : Measure ℝ)
    (r : ℝ) (active : Prop) : Prop :=
  (∀ g : ℝ → ℝ, Continuous g →
    ((¬ H.Settles X ω ν g) ↔ active ∧ g r ≠ g (-r))) ∧
  (∀ c, CrossesWithMargin (H.latentReport X ω ν id) c ↔ active ∧ c ∈ Ioo (-r) r) ∧
  (∃ c, Tendsto (H.latentLoss X ω ν) atTop (𝓝 c)) ∧
  (active → H.AllEndpointMixtures X ω ν r ∧
    Tendsto (H.latentLoss X ω ν) atTop (𝓝 (r ^ 2)) ∧
    ∀ c, MapClusterPt c atTop (H.latentReport X ω ν id) ↔ c ∈ Icc (-r) r)

theorem adaptive_endpoint_choices (D : EndpointPrior (flatReward r) W)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hu : |u| ≤ 1)
    (hx : Follows P H u X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.EndpointChoices X ω (D.rule.prior (flatReward r)) r
      (H.Growing X ω ∧ r ≤ |u|) := by
  let _ := flat_probability hr.1
  let ν := D.rule.prior (flatReward r)
  have hm := (flat_normalized hr).trans_ne one_ne_zero
  have hn : ν ProductModel.unitInterval ≠ 0 := (D.rule.normalized _).trans_ne hm
  have h₁ := flat_radius hr
  have h₂ : priorRadius ν = r := (D.rule.radius hm).trans h₁
  filter_upwards [hx.ae_diffuse_criterion hb hu, hx.ae_signal_path hb,
    hx.ae_cost_regular hb hu hn (by rw [unstable_empty]; simp)] with ω hs hp hc
  have hh (g : ℝ → ℝ) (hg : Continuous g) :
      (¬ H.Settles X ω ν g) ↔ (H.Growing X ω ∧ r ≤ |u|) ∧ g r ≠ g (-r) := by
    rw [and_assoc, ← h₁]
    exact hs _ inferInstance inferInstance hm W D g hg
  refine ⟨hh, fun c => ?_, hc, fun h => ?_⟩
  · by_cases ht : H.Growing X ω ∧ r ≤ |u|
    · rw [and_iff_right ht, D.signed_crossing (hp ht.1) hu (h₁.trans_le ht.2) hm, h₁]
    refine iff_of_false (fun h => ht (((hh id continuous_id).mp ?_).1)) (fun he => ht he.1)
    rintro ⟨a, ha⟩
    exact h.not_tendsto a ha
  have h' := hp h.1
  have he := h₁.trans_le h.2
  refine ⟨?_, ?_, fun c => ?_⟩
  · simpa only [h₁] using D.mixtures h' hu he hm
  · simpa only [h₂] using h'.radius_cost hu hn (h₂.trans_le h.2)
  simpa only [h₁] using D.signed_cluster h' hu he hm c

theorem power_endpoint_choices (D : EndpointPrior (flatReward r) W)
    (hr : r ∈ Ioc (0 : ℝ) 1) (ha : 0 ≤ α) (hu : |u| ≤ 1)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, (powerPlan α).EndpointChoices X ω (D.rule.prior (flatReward r)) r
      (α ≤ 1 / 2 ∧ r ≤ |u|) := by
  simpa only [power_growing_iff] using adaptive_endpoint_choices D hr hu hx (power_bounded ha)

end Rati.SLT.DiscountProbe.ProbePlan
