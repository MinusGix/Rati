/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ArchiveActions
import RatiSLT.PosteriorRegret
import RatiSLT.PopulationScalar

/-!
# Essential payoff differences on an arbitrary moment archive

For affine expected utilities two-point priors suffice, even in
the presence of ties. The prior-specific statement also covers
nonlinear continuous utilities.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]
    {P : ∀ n, LawFamily Population (A n)} {J : ℕ → Prop}
    {ρ : Measure Population} [IsProbabilityMeasure ρ]
    {B : Type*} [Fintype B] [Nonempty B]

open Channel Rati.Math
variable {u : Population → B → ℝ}

/-- True also for nonlinear continuous payoffs and arbitrary fixed priors. -/
theorem ActionArchive.posterior_value_iff (hc : ActionArchive P J)
    (hu : ∀ a, Continuous (fun μ => u μ a)) {R : Rule A B}
    (hr : ∀ n, (P n).MaximizesReward ρ u (R n)) :
    Tendsto (fun n => (P n).policyValue ρ u (R n)) atTop
        (𝓝 (∫ μ, finMax (u μ) ∂ρ)) ↔
      ∃ s : Set Population, MeasurableSet s ∧ ρ sᶜ = 0 ∧ ∀ μ ∈ s, ∃ a, ∀ ν ∈ s,
        (∀ j, orderFeatures J j μ = orderFeatures J j ν) → stateOptimal u ν a := by
  have he := hc.prior_iff (ρ := ρ) (bounded_regret hu)
  unfold LearnsActions AECommonAction CommonActionOn at he
  simp_rw [fun n => (P n).optimalRisk_eq_gap hu (hr n), actionRegret_zero] at he
  rw [← he]
  constructor
  · intro h
    simpa only [sub_self] using h.const_sub (∫ μ, finMax (u μ) ∂ρ)
  intro h
  simpa only [sub_sub_cancel, sub_zero] using h.const_sub (∫ μ, finMax (u μ) ∂ρ)

theorem affine_orderFeatures (J : ℕ → Prop) (j : {k : ℕ // 0 < k ∧ J k}) :
    (mixtures Signal).Affine (orderFeatures J j) :=
  affine_mean (fun _ => power_integrable _ _)

theorem ActionArchive.regret_iff (hc : ActionArchive P J)
    (hu : ∀ a, Continuous (fun μ => u μ a))
    (ha : ∀ a, (mixtures Signal).Affine (fun μ => u μ a)) :
    (∃ R, ActsUniformly (fun i => (P i).law) (actionRegret u) R) ↔
      ∀ a, Essential u a → ∀ b, Essential u b →
        Estimable (fun i => (P i).law) (fun μ => u μ a - u μ b) := by
  rw [hc.uniform_iff (continuous_actionRegret hu) (actionRegret_nonneg _),
    common_iff_gaps hu ha (affine_orderFeatures J)]
  constructor
  · intro h a ha b hb
    apply (hc.moments.estimable_iff ((hu a).sub (hu b))).mpr
    exact fun μ ν he => h a ha b hb μ ν fun j => he _ j.property.1 j.property.2
  intro h a ha b hb μ ν he
  exact (hc.moments.estimable_iff ((hu a).sub (hu b))).mp (h a ha b hb)
    μ ν fun j hj hp => he ⟨j, hj, hp⟩

theorem ActionArchive.affine_pair_iff (hc : ActionArchive P J)
    (hu : ∀ a, Continuous (fun μ => u μ a))
    (ha : ∀ a, (mixtures Signal).Affine (fun μ => u μ a)) :
    (∀ y : Bool → Population, LearnsActions P
      (listPrior y : Measure Population) (actionRegret u)) ↔
      (∃ R, ActsUniformly (fun i => (P i).law) (actionRegret u) R) := by
  rw [hc.uniform_iff (continuous_actionRegret hu) (actionRegret_nonneg _)]
  refine ⟨fun h => (common_iff_pairs hu ha (affine_orderFeatures J)).mpr ?_,
    fun h y => (hc.prior_iff (bounded_regret hu)).mpr (common_action_ae h _)⟩
  intro μ ν he
  let y (b : Bool) := if b then μ else ν
  obtain ⟨s, hm, hz, hc⟩ := (hc.prior_iff (bounded_regret hu)).mp (h y)
  have hμ : μ ∈ s := listPrior_full hm hz true
  have hν : ν ∈ s := listPrior_full hm hz false
  obtain ⟨a, ha⟩ := hc μ hμ
  exact ⟨a, actionRegret_zero.mp (ha _ hμ fun _ => rfl), actionRegret_zero.mp (ha _ hν he)⟩

end Rati.SLT.DiscountProbe.FreshPanel
