/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DerivativeLearning
import RatiSLT.ResponsePosterior
import RatiSLTExamples.DecisionCounts

/-! # The derivative threshold for a power schedule

At age i ≥ 1, apply input i^(-α). Order k is observable if and
only if αk ≤ 1/2. Equality gives logarithmically divergent strength.
This includes response functions with infinitely many nonzero terms.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω}
    {H J : ProbePlan} {f g : ℝ → ℝ} {k : ℕ} {s : Stream} {u v : ℝ}
open Channel
variable {Θ : Type*} [Fintype Θ] {r : Θ → ℝ → ℝ} {i : Θ} {π : ProbDist Θ ℝ}
    {A : Type*} [Fintype A] [Nonempty A] {w : Θ → A → ℝ}
variable {α : ℝ}

theorem power_inputs (ha : 0 < α) (X : ℕ → Ω → Bool) (ω : Ω) :
    Tendsto ((powerPlan α).inputs X ω) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem power_visible (α : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (k : ℕ) :
    visible ((powerPlan α).inputs X ω) k ↔ α * k ≤ 1 / 2 := by
  have he (i : ℕ) : (powerPlan α).inputs X ω i ^ k = decay (α * k) (i + 1) := by
    change decay α (i + 1) ^ k = _
    rw [decay, decay, ← Real.rpow_mul_natCast (by positivity), neg_mul]
  rw [visible, ← cumulative_decay_diverges_iff, cumulative_diverges_iff]
  simp_rw [he]
  exact not_congr (summable_nat_add_iff 1 (f := fun i => decay (α * k) i ^ 2))

theorem power_derivative_iff (ha : 0 < α) (hk : 0 < k) :
    (∃ e, (powerPlan α).recoversDerivative vanishingResponses k e) ↔ α * k ≤ 1 / 2 := by
  rw [vanishing_derivative_iff hk]
  constructor
  · intro h
    have he := h (fun _ => 0) ⟨analyticAt_const, rfl⟩
    obtain ⟨s, hs⟩ := he.exists
    exact (power_visible _ _ _ _).mp (hs (power_inputs ha coord s))
  intro ht f _
  exact ae_of_all _ fun s _ => (power_visible _ _ _ _).mpr ht

theorem power_derivatives (ha : 0 < α) (hf : AnalyticAt ℝ f 0) :
    let H := powerPlan α
    ∀ᵐ s ∂(H.readout f).actionLaw 1, ∀ k : ℕ, α * k ≤ 1 / 2 →
      Tendsto (fun n => H.logitEstimate k n (history coord n s))
        atTop (𝓝 (iteratedDeriv k f 0)) := by
  intro H
  filter_upwards [((H.readout f).follows_actionLaw 1).logit_limit hf] with s hs k hk
  exact hs (power_inputs ha coord s) k ((power_visible _ _ _ _).mpr hk)

theorem power_response_overlap (ha : 0 < α)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (s : Stream) :
    let H := powerPlan α
    s ∈ (H.readout f).overlapSet 1 (H.readout g) 1 ↔
      ∀ k : ℕ, α * k ≤ 1 / 2 → iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
  simpa only [agrees, power_visible] using readout_overlap (power_inputs ha coord s) hf hg

theorem power_response_value (ha : 0 < α) (hr : ∀ j, AnalyticAt ℝ (r j) 0) :
    let F := (powerPlan α).responses r
    Tendsto (fun n => (recordChannel F (fun _ => 1) n).bayesValue π w)
      atTop (𝓝 (informedValue π.prob w)) ↔
      ∀ i, 0 < π i → ∃ a, ∀ j, 0 < π j →
        (∀ k : ℕ, α * k ≤ 1 / 2 → iteratedDeriv k (r i) 0 = iteratedDeriv k (r j) 0) →
          stateOptimal w j a :=
  response_value_iff hr (power_inputs ha coord) (power_visible α coord)

end Rati.SLT.DiscountProbe.ProbePlan
