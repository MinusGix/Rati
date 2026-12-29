/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorActions
import RatiSLT.BayesFeatures
import Rati.Learning.AlmostActions

/-! # Learning finite actions under a prior

The condition for vanishing optimal expected loss is existence
of a common zero-loss action for each indistinguishable group
of truths on one set of prior probability one. This covers ties
and permits bounded measurable loss functions.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W B I : Type*} [MeasurableSpace W] [Fintype B] [Nonempty B]
    {π : Measure W} [IsProbabilityMeasure π] {L : W → B → ℝ}
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : ∀ i, LawFamily W (A i)}
    {f : I → W → ℝ}

def LearnsActions (P : ∀ i, LawFamily W (A i)) (π : Measure W) (L : W → B → ℝ) :=
  Tendsto (fun n => (P n).optimalRisk π L) atTop (𝓝 0)

theorem posterior_action_limit (hl : BoundedLoss L) {R : Rule A B}
    (hR : ∀ n, (P n).PosteriorOptimal π L (R n)) :
    Tendsto (fun n => (P n).policyRisk π L (R n)) atTop (𝓝 0) ↔ LearnsActions P π L := by
  simp_rw [fun n => (hR n).risk_eq hl]
  rfl

theorem action_learning_of_ae (hl : BoundedLoss L) {R : Rule A B}
    (h : ∀ᵐ w ∂π, Tendsto
      (fun n => actionLoss (fun i => (P i).law) L R n w) atTop (𝓝 0)) :
    LearnsActions P π L := by
  obtain ⟨M, _, hb⟩ := hl.bound
  let r (n : ℕ) := actionLoss (fun i => (P i).law) L R n
  have hi (n) : Integrable (r n) π := (P n).actionLoss_integrable hl _
  have hu (n w) : ‖r n w‖ ≤ M := by
    have hn : 0 ≤ r n w := Finset.sum_nonneg fun a _ =>
      mul_nonneg (((P n).law w).nonneg a) (hl.nonneg _ _)
    rw [Real.norm_of_nonneg hn]
    exact (ProbDist.expect_mono _ (g := fun _ => M) (fun _ => hb _ _)).trans_eq
      (ProbDist.expect_const _ _)
  have ht := tendsto_integral_of_dominated_convergence (μ := π) (fun _ => M)
    (F := r) (f := fun _ => 0) (fun n => (hi n).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall (hu n)) h
  rw [integral_zero] at ht
  exact squeeze_zero (fun n => (P n).policyRisk_nonneg hl.nonneg _)
    (fun n => (P n).optimalRisk_le hl (R n)) ht

theorem common_action_of_small_risk (hl : BoundedLoss L)
    (ht : Transfers (fun i => (P i).law) f)
    (h : ∀ ε > 0, ∃ n, (P n).optimalRisk π L < ε) :
    AECommonAction π f L := by
  let R := fun i => (P i).posteriorAction π L
  let r := actionLoss (fun i => (P i).law) L R
  have hi (n) : Integrable (r n) π := (P n).actionLoss_integrable hl _
  have hn (n w) : 0 ≤ r n w := Finset.sum_nonneg fun a _ =>
    mul_nonneg (((P n).law w).nonneg a) (hl.nonneg _ _)
  obtain ⟨u, hu⟩ := ae_sequence_of_small_integrals hn hi h
  exact ht.ae_common (u := u) (R := R) hl.nonneg hu

theorem optimalRisk_floor (hl : BoundedLoss L) (ht : Transfers (fun i => (P i).law) f)
    (hn : ¬ AECommonAction π f L) :
    ∃ c > 0, ∀ n, c ≤ (P n).optimalRisk π L := by
  by_contra! h
  exact hn (common_action_of_small_risk hl ht h)

variable [TopologicalSpace W] [T2Space W] [OpensMeasurableSpace (W × (B → ℝ))]
    [(π.map (fun x => (x, L x))).InnerRegularCompactLTTop]

theorem learns_actions_iff (hl : BoundedLoss L) (ht : Transfers (fun i => (P i).law) f)
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable (fun i => (P i).law) (f j)) :
    LearnsActions P π L ↔ AECommonAction π f L := by
  refine ⟨fun h => common_action_of_small_risk hl ht fun _ hε =>
    (h.eventually (gt_mem_nhds hε)).exists, fun h => ?_⟩
  obtain ⟨M, hm, hb⟩ := hl.bound
  obtain ⟨_, ha⟩ := h.acts hf he hl.measurable hm hl.nonneg hb
  exact action_learning_of_ae hl ha

end Rati.SLT.LawFamily
