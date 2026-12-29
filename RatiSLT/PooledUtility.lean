/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DiffuseActions
import RatiSLT.ArchiveUtility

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
        (∀ j, S.features j μ = S.features j ν) → stateOptimal u ν a :=
  (pooled_action_archive hs).posterior_value_iff hu hr

theorem affine_features (S : Schedule) (j : S.PooledOrder) :
    (mixtures Signal).Affine (S.features j) :=
  affine_orderFeatures (Pooled S) j

theorem pooled_regret_iff (hs : Vanishing S) (hu : ∀ a, Continuous (fun μ => u μ a))
    (ha : ∀ a, (mixtures Signal).Affine (fun μ => u μ a)) :
    (∃ R, ActsUniformly S.pooled (actionRegret u) R) ↔
      ∀ a, Essential u a → ∀ b, Essential u b →
        Estimable S.pooled (fun μ => u μ a - u μ b) :=
  (pooled_action_archive hs).regret_iff hu ha

theorem pooled_affine_pair_iff (hs : Vanishing S) (hu : ∀ a, Continuous (fun μ => u μ a))
    (ha : ∀ a, (mixtures Signal).Affine (fun μ => u μ a)) :
    (∀ y : Bool → Population, LearnsActions S.pooledFamily
      (listPrior y : Measure Population) (actionRegret u)) ↔
      (∃ R, ActsUniformly S.pooled (actionRegret u) R) :=
  (pooled_action_archive hs).affine_pair_iff hu ha

theorem pooled_universal_regret (hs : Vanishing S) (hu : ∀ a, Continuous (fun μ => u μ a)) :
    (∀ π : Measure Population, IsProbabilityMeasure π →
      LearnsActions S.pooledFamily π (actionRegret u)) ↔
      (∃ R, ActsUniformly S.pooled (actionRegret u) R) :=
  (pooled_all_action_iff hs (bounded_regret hu)).trans
    (pooled_action_uniform_iff hs (continuous_actionRegret hu) (actionRegret_nonneg _)).symm

end Rati.SLT.DiscountProbe.FreshPanel
