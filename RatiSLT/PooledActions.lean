/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledPrior
import RatiSLT.ArchiveActions

/-! # Actions based on retained panels

If the pooled moments agree, uniform absolute continuity holds
over all record lengths. Thus even when optimizers need not be
unique, deciding well means that the truths with each given
pooled moment profile have a common optimum.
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

theorem pooled_transfers (hs : Vanishing S) : Transfers S.pooled S.features := by
  intro μ ν he
  have ha (i) : bhattacharyya (S.experiments i μ) (S.experiments i ν) =
      affinity (S.m i) (S.d i) μ ν ^ S.N i := bhattacharyya_iid _ _ _
  refine uniformAC_prefix (p := fun i => S.experiments i μ) (q := fun i => S.experiments i ν)
    (fun i w => ?_) (fun i => (ha i).symm ▸ pow_pos (record_affinity_positive _ _ _ _) _) ?_
  · simp only [Schedule.experiments, ProbDist.iid_apply]
    exact Finset.prod_pos fun j _ => record_positive ν (w j) (S.d i)
  have h := summable_cost (μ := μ) (ν := ν) hs fun j hj hp => he ⟨j, hj, hp⟩
  unfold panelCost at h
  simpa only [ha, Real.log_pow, mul_neg] using h

theorem pooled_action_archive (hs : Vanishing S) :
    ActionArchive S.pooledFamily (Pooled S) :=
  ⟨(pooled_archive hs).read, pooled_transfers hs⟩

omit [Fintype B] in
theorem pooled_action_uniform_iff [Finite B] (hs : Vanishing S)
    (hl : ∀ a, Continuous (fun μ => L μ a)) (hn : ∀ μ a, 0 ≤ L μ a) :
    (∃ R, ActsUniformly S.pooled L R) ↔ CommonActionOn S.features L univ :=
  (pooled_action_archive hs).uniform_iff hl hn

omit [Fintype B] in
theorem pooled_action_pointwise_iff [Finite B] (hs : Vanishing S)
    (hl : ∀ a, Continuous (fun μ => L μ a)) (hn : ∀ μ a, 0 ≤ L μ a) :
    (∃ R, Acts S.pooled L R) ↔ CommonActionOn S.features L univ :=
  (pooled_action_archive hs).pointwise_iff hl hn

theorem pooled_prior_action_iff (hs : Vanishing S) (hl : BoundedLoss L) :
    LearnsActions S.pooledFamily π L ↔ AECommonAction π S.features L :=
  (pooled_action_archive hs).prior_iff hl

theorem pooled_action_floor (hs : Vanishing S) (hl : BoundedLoss L)
    (hn : ¬ AECommonAction π S.features L) :
    ∃ c > 0, ∀ n, c ≤ (S.pooledFamily n).optimalRisk π L :=
  (pooled_action_archive hs).floor hl hn

theorem pooled_list_action_iff (hs : Vanishing S) (hl : BoundedLoss L) :
    (∀ y : B → Population, LearnsActions S.pooledFamily (listPrior y : Measure Population) L) ↔
      CommonActionOn S.features L univ :=
  (pooled_action_archive hs).lists_iff hl

theorem pooled_all_action_iff (hs : Vanishing S) (hl : BoundedLoss L) :
    (∀ π : Measure Population, IsProbabilityMeasure π → LearnsActions S.pooledFamily π L) ↔
      CommonActionOn S.features L univ :=
  (pooled_action_archive hs).all_priors_iff hl

theorem pooled_action_witness (hs : Vanishing S) (hl : BoundedLoss L)
    (hn : ¬ CommonActionOn S.features L univ) :
    ∃ y : B → Population, ∃ c > 0, ∀ n,
      c ≤ (S.pooledFamily n).optimalRisk (listPrior y : Measure Population) L :=
  (pooled_action_archive hs).witness hl hn

end Rati.SLT.DiscountProbe.FreshPanel
