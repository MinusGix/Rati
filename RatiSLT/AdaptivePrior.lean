/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FinitePosterior
import RatiSLT.ProbePrior
import RatiSLT.ProductPrior

/-! # Exact criteria for learning reward on arbitrary adaptive histories

All priors can be compared on one event of probability one. The
information may diverge on some paths and stay finite on others.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open ProductModel ScaleIdentity
variable {μ : Measure ℝ}

theorem latentLoss_joint [IsFiniteMeasure μ] (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (n : ℕ) :
    H.latentLoss X ω μ n = posteriorMean (jointPrior μ) rewardSquare (fun w => w.1 ^ 2)
      (fun w => H.signalLikelihood X n ω (w.1 * w.2)) :=
  (posterior_slice μ (g := fun x => x ^ 2) (by fun_prop)
    (F := H.signalLikelihood X n ω) (continuous_likelihood _ _)).symm

namespace FinitePath
variable [IsFiniteMeasure μ] (hf : H.FinitePath u X ω z)
include hf

theorem direct_limit (hu : |u| ≤ 1) (hμ : μ ProductModel.unitInterval ≠ 0) :
    Tendsto (H.directLoss X ω μ) atTop (𝓝 (historyCost μ ProductModel.unitInterval
      (fun x => x ^ 2) id (H.realized X ω) u z)) :=
  hf.posterior_limit hu measurableSet_Icc (measure_ne_top _ _) (pos_iff_ne_zero.mpr hμ)
    (by fun_prop) (fun _ hx => sq_mem hx) measurable_id (fun _ hx => abs_le.mpr hx)

theorem latent_limit (hu : |u| ≤ 1) (hμ : μ ProductModel.unitInterval ≠ 0) :
    Tendsto (H.latentLoss X ω μ) atTop (𝓝 (historyCost (jointPrior μ) rewardSquare
      (fun w => w.1 ^ 2) (fun w => w.1 * w.2) (H.realized X ω) u z)) := by
  have hh := hf.posterior_limit hu (measurableSet_Icc.prod measurableSet_Icc)
    (joint_finite μ) (joint_pos hμ) (g := fun w => w.1 ^ 2) (by fun_prop)
    (fun _ hw => sq_mem hw.1) (by fun_prop) reward_signal_mem
  exact hh.congr fun n => (latentLoss_joint _ _ _ _).symm

theorem direct_iff (hu : |u| ≤ 1) (hμ : μ ProductModel.unitInterval ≠ 0) :
    Tendsto (H.directLoss X ω μ) atTop (𝓝 0) ↔ ¬OffZero μ := by
  rw [← prior_zero_iff]
  exact hf.cost_zero_iff hu measurableSet_Icc (measure_ne_top _ _) (pos_iff_ne_zero.mpr hμ)
    (g := fun x => x ^ 2) (by fun_prop) (fun _ hx => sq_mem hx) measurable_id
    (fun _ hx => abs_le.mpr hx)

theorem latent_iff (hu : |u| ≤ 1) (hμ : μ ProductModel.unitInterval ≠ 0) :
    Tendsto (H.latentLoss X ω μ) atTop (𝓝 0) ↔ ¬OffZero μ := by
  have hh := hf.cost_zero_iff hu (measurableSet_Icc.prod measurableSet_Icc)
    (joint_finite μ) (joint_pos hμ) (g := fun w => w.1 ^ 2) (by fun_prop)
    (fun _ hw => sq_mem hw.1) (by fun_prop) reward_signal_mem
  rw [posterior_joint_const μ (g := fun x => x ^ 2) (by fun_prop)] at hh
  rw [← prior_zero_iff]
  simpa only [← latentLoss_joint, priorCost] using hh

end FinitePath

theorem point_losses (ho : ¬OffZero μ) (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :
    Tendsto (H.directLoss X ω μ) atTop (𝓝 0) ∧ Tendsto (H.latentLoss X ω μ) atTop (𝓝 0) :=
  ⟨tendsto_const_nhds.congr (fun _ => (priorCost_point ho _).symm),
    tendsto_const_nhds.congr (fun _ => (priorCost_point ho _).symm)⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_learn_prior_iff (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
      (Tendsto (H.directLoss X ω μ) atTop (𝓝 0) ↔
        ¬OffZero μ ∨ H.Growing X ω ∧ 0 ∈ μ.support) ∧
      (Tendsto (H.latentLoss X ω μ) atTop (𝓝 0) ↔
        ¬OffZero μ ∨ H.Growing X ω ∧ inverseMass μ = ∞) := by
  filter_upwards [hx.ae_finite, hx.ae_prior_criteria hb] with ω hf hg μ hi hμ
  by_cases ho : OffZero μ
  · by_cases ht : H.Growing X ω
    · simpa only [ho, ht, not_true, false_or, true_and] using hg ht μ hi hμ
    obtain ⟨z, hz⟩ := hf ht
    have hu : |(0 : ℝ)| ≤ 1 := by norm_num
    simp only [ht, false_and, or_false]
    exact ⟨hz.direct_iff hu hμ, hz.latent_iff hu hμ⟩
  obtain ⟨hd, hl⟩ := point_losses ho H X ω
  exact ⟨iff_of_true hd (Or.inl ho), iff_of_true hl (Or.inl ho)⟩

end Rati.SLT.DiscountProbe.ProbePlan
