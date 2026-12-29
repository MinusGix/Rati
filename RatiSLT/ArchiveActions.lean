/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MomentArchive
import RatiSLT.ActionWitness

/-!
# One criterion for acting from an archive

The readout direction is the same as for numerical answers. For the
converse, every action that would fail at one population must become
rare at each population with the same observable moments. This handles
ties and menus with more than two choices.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]
    {P : ∀ n, LawFamily Population (A n)} {J : ℕ → Prop}
    {ρ : Measure Population} [IsProbabilityMeasure ρ]
    {B : Type*} [Fintype B] [Nonempty B] {ℓ : Population → B → ℝ}

structure ActionArchive (P : ∀ n, LawFamily Population (A n)) (J : ℕ → Prop) : Prop where
  read : ∀ k, 0 < k → J k → Estimable (fun i => (P i).law) (moment k)
  transfer : Transfers (fun i => (P i).law) (orderFeatures J)

namespace ActionArchive

theorem moments (h : ActionArchive P J) : MomentArchive P J :=
  ⟨h.read, fun μ ν e => (h.transfer μ ν e).overlap⟩

omit [Fintype B] in
theorem uniform_iff [Finite B] (h : ActionArchive P J)
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a) :
    (∃ R, ActsUniformly (fun i => (P i).law) ℓ R) ↔ CommonActionOn (orderFeatures J) ℓ univ := by
  obtain ⟨_, hm, hb⟩ := (BoundedLoss.of_continuous hl hn).bound
  exact uniform_action_iff h.transfer (fun _ => continuous_moment _)
    (fun j => h.read _ j.property.1 j.property.2) hl hm hn hb

omit [Fintype B] in
theorem pointwise_iff [Finite B] (h : ActionArchive P J)
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a) :
    (∃ R, Acts (fun i => (P i).law) ℓ R) ↔ CommonActionOn (orderFeatures J) ℓ univ := by
  refine ⟨fun ⟨_, hr⟩ => h.transfer.common_of_acts hn hr, fun hc => ?_⟩
  obtain ⟨R, hr⟩ := (h.uniform_iff hl hn).mpr hc
  exact ⟨R, hr.acts hn⟩

theorem prior_iff (h : ActionArchive P J) (hl : BoundedLoss ℓ) :
    LearnsActions P ρ ℓ ↔ AECommonAction ρ (orderFeatures J) ℓ :=
  learns_actions_iff hl h.transfer (fun _ => continuous_moment _)
    (fun j => h.read _ j.property.1 j.property.2)

theorem floor (h : ActionArchive P J) (hl : BoundedLoss ℓ)
    (hn : ¬ AECommonAction ρ (orderFeatures J) ℓ) :
    ∃ c > 0, ∀ n, c ≤ (P n).optimalRisk ρ ℓ :=
  optimalRisk_floor hl h.transfer hn

theorem lists_iff (h : ActionArchive P J) (hl : BoundedLoss ℓ) :
    (∀ y : B → Population, LearnsActions P (listPrior y : Measure Population) ℓ) ↔
      CommonActionOn (orderFeatures J) ℓ univ := by
  simp_rw [h.prior_iff hl]
  exact common_action_lists

theorem all_priors_iff (h : ActionArchive P J) (hl : BoundedLoss ℓ) :
    (∀ ρ : Measure Population, IsProbabilityMeasure ρ → LearnsActions P ρ ℓ) ↔
      CommonActionOn (orderFeatures J) ℓ univ :=
  ⟨fun ha => (h.lists_iff hl).mp fun _ => ha _ inferInstance,
    fun he _ _ => (h.prior_iff hl).mpr (common_action_ae he _)⟩

theorem witness (h : ActionArchive P J) (hl : BoundedLoss ℓ)
    (hn : ¬ CommonActionOn (orderFeatures J) ℓ univ) :
    ∃ y : B → Population, ∃ c > 0, ∀ n,
      c ≤ (P n).optimalRisk (listPrior y : Measure Population) ℓ :=
  action_witness hl h.transfer hn

end ActionArchive

end Rati.SLT.DiscountProbe.FreshPanel
