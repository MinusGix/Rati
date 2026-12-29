/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointDynamics
import RatiSLT.BinaryStream
import RatiSLTExamples.EndpointChoices

/-! # A diffuse prior whose decisions oscillate on all four clocks

The critical example uses the actual independent binary stream at
signal one. The prior is fixed before observing the stream. Its
support, the magnitude law and every square cost agree exactly
with those for a uniform reward.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation Rati.Learning.Tube
open MeasureTheory Filter Set Real
open scoped Topology

variable {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {u : ℝ}
  {w U V : ℕ → ℝ}
open ProductModel ProductModel.Edge SignRule
variable {μ : Measure ℝ} {g : ℝ → ℝ} {r a b c ε t : ℝ} {j n : ℕ}
  {A : Blocks}
variable {ν : Measure ℝ} {φ : ℕ → ℕ} {D : EndpointPrior μ longWindow}
open BinaryEvidence

/-- The observations can be counted by any of these four rules. -/
structure FourDecisionWeights (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) : Prop where
  ordinary : H.DecisionWeights X ω count
  strength : H.DecisionWeights X ω (H.infoStep X ω)
  fisher : H.DecisionWeights X ω ((H.fisherPlan u).infoStep X ω)
  logarithmic : H.DecisionWeights X ω (H.fisherStep u X ω)

theorem SignalPath.four_weights (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
    (hm : Antitone (H.infoStep X ω)) : H.FourDecisionWeights u X ω :=
  ⟨h.count_weights hu hm, h.strength_weights hu, h.fisher_weights hu, h.log_weights hu⟩

variable {α : ℝ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The event works simultaneously for all radii and all gradual
perturbations. The first three weights require no monotonicity. -/
theorem adaptive_endpoint_frequencies (hu : |u| ≤ 1) (hx : Follows P H u X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      H.DecisionWeights X ω (H.infoStep X ω) ∧
      H.DecisionWeights X ω ((H.fisherPlan u).infoStep X ω) ∧
      H.DecisionWeights X ω (H.fisherStep u X ω) ∧
      (Antitone (H.infoStep X ω) → H.FourDecisionWeights u X ω) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, r ≤ |u| → ∀ D : EndpointPrior (flatReward r) longWindow,
        D.Gradual → H.EndpointDynamics X ω (D.rule.prior (flatReward r)) r := by
  filter_upwards [hx.ae_signal_path hb] with ω hh ht
  have h := hh ht
  refine ⟨h.strength_weights hu, h.fisher_weights hu, h.log_weights hu,
    h.four_weights hu, fun r hr hu' D hd => ?_⟩
  let _ := flat_probability hr.1
  have he := flat_radius hr
  simpa only [he] using D.dynamics h hu ((flat_normalized hr).trans_ne one_ne_zero)
    (he.trans_le hu') hd (hr.1.trans_eq he.symm)

theorem power_endpoint_frequencies (ha : α ∈ Icc (0 : ℝ) (1 / 2))
    (hu : |u| ≤ 1) (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, (powerPlan α).FourDecisionWeights u X ω ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, r ≤ |u| → ∀ D : EndpointPrior (flatReward r) longWindow,
        D.Gradual → (powerPlan α).EndpointDynamics X ω (D.rule.prior (flatReward r)) r := by
  filter_upwards [adaptive_endpoint_frequencies hu hx (power_bounded ha.1)] with ω hh
  obtain ⟨_, _, _, hw, he⟩ := hh (power_grows ha.2 X ω)
  exact ⟨hw (power_decreasing ha.1 X ω), he⟩

theorem critical_endpoint_frequencies (he : 0 < ε) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
      ν.support = ProductModel.unitInterval ∧
      (∀ s : Set ℝ, MeasurableSet s → |ν.real s - (flatReward 1).real s| < ε) ∧
      magnitudeLaw ν = magnitudeLaw (flatReward 1) ∧
      (∀ (ω : BinaryEvidence.Stream) n,
        (powerPlan (1 / 2)).latentReport coord ω (flatReward 1) id n = 0 ∧
        (powerPlan (1 / 2)).latentLoss coord ω ν n =
          (powerPlan (1 / 2)).latentLoss coord ω (flatReward 1) n) ∧
      ∀ᵐ ω ∂streamLaw (fun i => decay (1 / 2) (i + 1)),
        (powerPlan (1 / 2)).FourDecisionWeights 1 coord ω ∧
        (powerPlan (1 / 2)).EndpointDynamics coord ω ν 1 ∧
        Tendsto ((powerPlan (1 / 2)).latentLoss coord ω ν) atTop (𝓝 1) := by
  have hr : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨D, hd, hi, hn, hs, ht, hm, hsq⟩ :=
    flat_gradual_perturbation (Ω := BinaryEvidence.Stream) hr he longWindow
  refine ⟨_, hi, hn, hs, ht, hm, hsq _ _, ?_⟩
  have hx : Follows (streamLaw (fun i => decay (1 / 2) (i + 1))) (powerPlan (1 / 2)) 1 coord := by
    simpa only [powerPlan, mul_one] using
      follows_fixed (coord_sample (fun i => decay (1 / 2) (i + 1)) 1)
  have ha : (1 : ℝ) / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hu : |(1 : ℝ)| ≤ 1 := abs_one.le
  filter_upwards [power_endpoint_frequencies ha hu hx, power_endpoint_choices D hr ha.1 hu hx]
    with ω hw hc
  refine ⟨hw.1, hw.2 1 hr abs_one.ge D hd, ?_⟩
  simpa only [one_pow] using (hc.2.2.2 ⟨ha.2, abs_one.ge⟩).2.1

end Rati.SLT.DiscountProbe.ProbePlan
