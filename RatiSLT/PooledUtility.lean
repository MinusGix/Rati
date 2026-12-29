/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DiffuseActions
import RatiSLT.PosteriorRegret
import RatiSLT.PopulationScalar

/-! # The decision content of pooled moments

For continuous affine utility, learning a good action is equivalent
to estimating the payoff differences between essential actions.
Two-point priors suffice to test this criterion.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}
variable {g : Population → ℝ} {π : Measure Population} [IsProbabilityMeasure π]
variable {B : Type*} [Fintype B] [Nonempty B] {L : Population → B → ℝ}
open Channel Rati.Math
variable {u : Population → B → ℝ}

/-- True also for nonlinear continuous payoffs and arbitrary fixed priors. -/
theorem posterior_value_iff (hs : Vanishing S)
    (hu : ∀ a, Continuous (fun μ => u μ a)) {R : Rule S.Retained B}
    (hr : ∀ n, (S.pooledFamily n).MaximizesReward π u (R n)) :
    Tendsto (fun n => (S.pooledFamily n).policyValue π u (R n)) atTop
        (𝓝 (∫ μ, finMax (u μ) ∂π)) ↔
      ∃ s : Set Population, MeasurableSet s ∧ π sᶜ = 0 ∧ ∀ μ ∈ s, ∃ a, ∀ ν ∈ s,
        (∀ j, S.features j μ = S.features j ν) → stateOptimal u ν a := by
  have he := pooled_prior_action_iff (π := π) hs (bounded_regret hu)
  unfold LearnsActions AECommonAction CommonActionOn at he
  simp_rw [fun n => (S.pooledFamily n).optimalRisk_eq_gap hu (hr n), actionRegret_zero] at he
  rw [← he]
  constructor
  · intro h
    simpa only [sub_self] using h.const_sub (∫ μ, finMax (u μ) ∂π)
  intro h
  simpa only [sub_sub_cancel, sub_zero] using h.const_sub (∫ μ, finMax (u μ) ∂π)

theorem affine_features (S : Schedule) (j : S.PooledOrder) :
    (mixtures Signal).Affine (S.features j) :=
  affine_mean (fun _ => power_integrable _ _)

theorem pooled_regret_iff (hs : Vanishing S) (hu : ∀ a, Continuous (fun μ => u μ a))
    (ha : ∀ a, (mixtures Signal).Affine (fun μ => u μ a)) :
    (∃ R, ActsUniformly S.pooled (actionRegret u) R) ↔
      ∀ a, Essential u a → ∀ b, Essential u b →
        Estimable S.pooled (fun μ => u μ a - u μ b) := by
  rw [pooled_action_uniform_iff hs (continuous_actionRegret hu) (actionRegret_nonneg _),
    common_iff_gaps hu ha (affine_features S)]
  constructor
  · intro h a ha b hb
    apply (pooled_estimable_iff hs ((hu a).sub (hu b))).mpr
    exact fun μ ν he => h a ha b hb μ ν fun j => he _ j.property.1 j.property.2
  intro h a ha b hb μ ν he
  exact (pooled_estimable_iff hs ((hu a).sub (hu b))).mp (h a ha b hb)
    μ ν fun j hj hp => he ⟨j, hj, hp⟩

theorem pooled_affine_pair_iff (hs : Vanishing S) (hu : ∀ a, Continuous (fun μ => u μ a))
    (ha : ∀ a, (mixtures Signal).Affine (fun μ => u μ a)) :
    (∀ y : Bool → Population, LearnsActions S.pooledFamily
      (listPrior y : Measure Population) (actionRegret u)) ↔
      (∃ R, ActsUniformly S.pooled (actionRegret u) R) := by
  rw [pooled_action_uniform_iff hs (continuous_actionRegret hu) (actionRegret_nonneg _)]
  refine ⟨fun h => (common_iff_pairs hu ha (affine_features S)).mpr ?_,
    fun h y => (pooled_prior_action_iff hs (bounded_regret hu)).mpr (common_action_ae h _)⟩
  intro μ ν he
  let y (b : Bool) := if b then μ else ν
  obtain ⟨s, hm, hz, hc⟩ := (pooled_prior_action_iff hs (bounded_regret hu)).mp (h y)
  have hμ : μ ∈ s := listPrior_full hm hz true
  have hν : ν ∈ s := listPrior_full hm hz false
  obtain ⟨a, ha⟩ := hc μ hμ
  exact ⟨a, actionRegret_zero.mp (ha _ hμ fun _ => rfl), actionRegret_zero.mp (ha _ hν he)⟩

theorem pooled_universal_regret (hs : Vanishing S) (hu : ∀ a, Continuous (fun μ => u μ a)) :
    (∀ π : Measure Population, IsProbabilityMeasure π →
      LearnsActions S.pooledFamily π (actionRegret u)) ↔
      (∃ R, ActsUniformly S.pooled (actionRegret u) R) :=
  (pooled_all_action_iff hs (bounded_regret hu)).trans
    (pooled_action_uniform_iff hs (continuous_actionRegret hu) (actionRegret_nonneg _)).symm

end Rati.SLT.DiscountProbe.FreshPanel
