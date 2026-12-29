/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledPosterior
import RatiSLT.BayesFeatures

/-! # The exact criterion under a single fixed prior

Equality of pooled moments has to determine the answer on one
set of prior probability one. The quantifier is over every pair
in that set, even pairs which have zero joint prior probability.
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

abbrev Schedule.PooledOrder (S : Schedule) := {j : ℕ // 0 < j ∧ Pooled S j}

def Schedule.features (S : Schedule) (j : S.PooledOrder) := moment j.val

theorem pooled_determined_iff (S : Schedule) (π : Measure Population) (g : Population → ℝ) :
    AEDetermined π S.features g ↔
      ∃ s : Set Population, MeasurableSet s ∧ π sᶜ = 0 ∧
        ∀ μ ∈ s, ∀ ν ∈ s,
          (∀ j, 0 < j → Pooled S j → moment j μ = moment j ν) → g μ = g ν := by
  constructor
  · rintro ⟨s, hs, hp, h⟩
    exact ⟨s, hs, hp, fun μ hm ν hn he =>
      h μ hm ν hn fun j => he _ j.property.1 j.property.2⟩
  rintro ⟨s, hs, hp, h⟩
  exact ⟨s, hs, hp, fun μ hm ν hn he => h μ hm ν hn fun j hj hp' => he ⟨j, hj, hp'⟩⟩

open Real in
theorem pooled_overlap_lower (hs : Vanishing S)
    (he : ∀ j, 0 < j → Pooled S j → moment j μ = moment j ν) (n : ℕ) :
    exp (-(∑' i, panelCost S μ ν i)) ^ 2 / 2 ≤
      1 - tvDist (S.pooled n μ) (S.pooled n ν) := by
  have h := summable_cost hs he
  have ha (i) : bhattacharyya (S.experiments i μ) (S.experiments i ν) =
      affinity (S.m i) (S.d i) μ ν ^ S.N i := bhattacharyya_iid _ _ _
  have ht : exp (-(∑' i, panelCost S μ ν i)) ≤
      bhattacharyya (S.pooled n μ) (S.pooled n ν) := by
    unfold Schedule.pooled
    rw [accumulated_affinity (fun i => (ha i).symm ▸
      pow_pos (record_affinity_positive _ _ _ _) (S.N i)), exp_le_exp, neg_le_neg_iff]
    refine le_trans ?_ (h.sum_le_tsum (Finset.range n) (fun i _ => panelCost_nonneg S μ ν i))
    simp only [ha, log_pow, panelCost, mul_neg, le_refl]
  have hu := pow_le_pow_left₀ (exp_pos _).le (ht.trans (ProbDist.affinity_overlap _ _)) 2
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr (tvDist_le_one _ _)), sq_sqrt (by norm_num)] at hu
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hu

theorem pooled_overlap (hs : Vanishing S) : OverlapWithin S.pooledFamily S.features := by
  intro μ ν he
  exact ⟨_, by positivity, pooled_overlap_lower hs (μ := μ) (ν := ν)
    fun j hj hp => he ⟨j, hj, hp⟩⟩

theorem pooled_prior_iff (hs : Vanishing S) (hg : BoundedReport g) :
    VanishingRisk S.pooledFamily π g ↔ AEDetermined π S.features g :=
  vanishingRisk_iff_determined (pooled_overlap hs) hg
    (fun _ => continuous_moment _) (fun j => j.property.2.estimable hs j.property.1)

/-- Failure gives a positive bound simultaneously at all horizons,
including the first few panels at arbitrary mismatch. -/
theorem pooled_prior_floor (hs : Vanishing S) (hg : BoundedReport g)
    (hn : ¬ AEDetermined π S.features g) :
    ∃ c > 0, ∀ n, c ≤ (S.pooledFamily n).bayesLoss π g :=
  (pooled_overlap hs).floor hg hn

theorem pooled_prior_draw_iff (hs : Vanishing S) (hg : BoundedReport g) :
    Tendsto (fun n => PosteriorRisk.drawRisk π univ g (S.pooled n)) atTop (𝓝 0) ↔
      AEDetermined π S.features g :=
  (drawRisk_vanishes_iff (P := S.pooledFamily) hg).trans (pooled_prior_iff hs hg)

theorem pooled_prior_all (hs : Vanishing S) (hp : ∀ j, 0 < j → Pooled S j)
    (hg : BoundedReport g) : VanishingRisk S.pooledFamily π g := by
  rw [pooled_prior_iff hs hg, pooled_determined_iff]
  refine ⟨univ, MeasurableSet.univ, by simp, fun μ _ ν _ he => congrArg _ (population_ext ?_)⟩
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [moment_zero, moment_zero]
  exact he j hj (hp j hj)

end Rati.SLT.DiscountProbe.FreshPanel
