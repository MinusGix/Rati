/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledCriterion
import RatiSLT.PanelPosterior

/-! # Posterior risk for retained panels

Uniform estimation, vanishing squared error for the posterior
mean under every prior, and the version for every countable prior
have the same information threshold.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}
open MeasureTheory.LevyProkhorov
variable {D : Type*} [MetricSpace D] {F : Population → D}
variable {g : Population → ℝ}

theorem Schedule.continuous_pooled (S : Schedule) (n : ℕ) (w : S.Retained n) :
    Continuous fun μ => S.pooled n μ w :=
  continuous_finsetProd Finset.univ fun i _ => S.continuous_experiment i.val (w i)

def Schedule.pooledFamily (S : Schedule) (n : ℕ) : LawFamily Population (S.Retained n) where
  law := S.pooled n
  measurable a := (S.continuous_pooled n a).measurable

theorem pooled_atomic_iff (hs : Vanishing S) (hg : Continuous g) :
    (∀ π : Measure Population, IsProbabilityMeasure π → CountablePrior π →
      VanishingRisk S.pooledFamily π g) ↔ FromMoments (Pooled S) g :=
  (atomic_iff_separates (.of_continuous hg)).trans (pooled_separates_iff hs)

theorem pooled_bayes_iff (hs : Vanishing S) (hg : Continuous g) :
    (∀ π : Measure Population, IsProbabilityMeasure π → VanishingRisk S.pooledFamily π g) ↔
      FromMoments (Pooled S) g := by
  refine ⟨fun h => (pooled_atomic_iff hs hg).mp fun π hp _ => h π hp, fun h π hp => ?_⟩
  obtain ⟨_, hc⟩ := (pooled_consistent_iff hs hg).mpr h
  exact vanishingRisk_of_consistent (.of_continuous hg) hc

theorem pooled_moment_bayes_iff (hs : Vanishing S) (hk : 0 < k) :
    (∀ π : Measure Population, IsProbabilityMeasure π →
      VanishingRisk S.pooledFamily π (moment k)) ↔ Pooled S k :=
  (pooled_bayes_iff hs (continuous_moment k)).trans (from_pooled_moment_iff S hk)

theorem Testable.pooled (h : Testable S k) (hk : 0 < k) : Pooled S k := by
  have hw : ∀ᶠ i in atTop, width k ≤ S.m i := by
    rcases h.2 with ho | hm
    · rw [width_odd ho]
      exact ((enough_iff_budget _ _).mp h.1).2.positive_length hk
    exact hm.mono fun _ hi => (width_le_two k).trans hi
  intro hs
  obtain ⟨i, hm, hh, hl⟩ := (hw.and ((h.1.eventually (eventually_ge_atTop 1)).and
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)))).exists
  rw [pooledWeight, ite_eq_left hm] at hl
  exact hl.not_ge hh

/-- Retaining data upgrades separate consistency on every countable
list to one uniform estimator over the entire population family. -/
theorem pooled_of_fresh_lists (hs : Vanishing S) (hf : Continuous F)
    (h : ∀ e : ℕ → Population, ∃ R,
      Consistent (fun i n => S.experiments i (e n)) (F ∘ e) R) : Estimable S.pooled F :=
  (pooled_estimable_iff hs hf).mpr fun μ ν he =>
    (lists_iff_testable hs hf).mp h μ ν fun j hj ht => he j hj (ht.pooled hj)

/-- Universal consistency for all countable priors on fresh panels
upgrades to consistency for every prior when data are kept. -/
theorem pooled_of_fresh_atomic (hs : Vanishing S) (hg : Continuous g)
    (h : ∀ π : Measure Population, IsProbabilityMeasure π → CountablePrior π →
      VanishingRisk S.family π g) :
    ∀ π : Measure Population, IsProbabilityMeasure π → VanishingRisk S.pooledFamily π g :=
  (pooled_bayes_iff hs hg).mpr fun μ ν he =>
    (atomic_iff_testable hs hg).mp h μ ν fun j hj ht => he j hj (ht.pooled hj)

end Rati.SLT.DiscountProbe.FreshPanel
