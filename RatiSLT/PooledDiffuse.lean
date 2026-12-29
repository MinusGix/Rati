/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.DiffuseMeasure
import RatiSLT.PooledPrior
import RatiSLT.PopulationRange

/-! # Witnessing failure under a single diffuse prior

If two populations agree on pooled moments but disagree on a
continuous decision, take a uniform mixture along the segment
between them. This prior has no atoms. All its populations have
the same pooled moments and the answer is not constant almost surely.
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

def uniformWeight : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩

def path (μ ν : Population) (t : unitInterval) : Population :=
  populationMix μ ν (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem continuous_path (μ ν : Population) : Continuous (path μ ν) :=
  continuous_populationMix μ ν

theorem path_moment (μ ν : Population) (t : unitInterval) (j : ℕ) :
    moment j (path μ ν t) = (1 - t.val) * moment j μ + t.val * moment j ν :=
  populationMean_mix μ ν _ _ _ (power_integrable _ _) (power_integrable _ _)

theorem injective_path (hn : μ ≠ ν) : Function.Injective (path μ ν) := by
  obtain ⟨j, _, _, he⟩ := first_difference hn
  intro a b hab
  have hh := congrArg (moment j) hab
  rw [path_moment, path_moment] at hh
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (a.val - b.val) * (moment j μ - moment j ν) = 0 by
    linarith only [hh])).resolve_right (sub_ne_zero.mpr he)

def pathPrior (μ ν : Population) := uniformWeight.map (path μ ν)

theorem pathPrior_diffuse (hn : μ ≠ ν) :
    NullSingletonClass (pathPrior μ ν : Measure Population) :=
  Math.diffuse_map (μ := (volume : Measure unitInterval))
    (continuous_path μ ν).measurable (injective_path hn)

theorem pathPrior_obstruction (hg : Continuous g)
    (h : ∀ j, 0 < j → Pooled S j → moment j μ = moment j ν)
    (hn : g μ ≠ g ν) :
    ¬ AEDetermined (pathPrior μ ν : Measure Population) S.features g := by
  intro he
  obtain ⟨s, hs, hp, he⟩ := (pooled_determined_iff _ _ _).mp he
  have ha : ∀ᵐ t ∂(volume : Measure unitInterval), path μ ν t ∈ s := by
    rw [pathPrior, ProbabilityMeasure.map_apply' _ (continuous_path μ ν).measurable.aemeasurable
      hs.compl] at hp
    exact ae_iff.mpr hp
  obtain ⟨t, ht⟩ := ha.exists
  have hx : g ∘ path μ ν =ᵐ[volume] fun _ => g (path μ ν t) := by
    filter_upwards [ha] with u hu
    apply he _ hu _ ht
    intro j hj hv
    rw [path_moment, path_moment, h j hj hv]
    ring
  have : (volume : Measure unitInterval).IsOpenPosMeasure := Math.unitInterval_full_support
  have hu := Measure.eq_of_ae_eq hx (hg.comp (continuous_path μ ν)) continuous_const
  have hp₀ : path μ ν 0 = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [path, populationMix]
  have hp₁ : path μ ν 1 = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [path, populationMix]
  have hh := (congrFun hu 0).trans (congrFun hu 1).symm
  exact hn (by simpa only [Function.comp_apply, hp₀, hp₁] using hh)

theorem pathPrior_floor (hs : Vanishing S) (hg : Continuous g)
    (h : ∀ j, 0 < j → Pooled S j → moment j μ = moment j ν) (hn : g μ ≠ g ν) :
    ∃ c > 0, ∀ n, c ≤ (S.pooledFamily n).bayesLoss (pathPrior μ ν : Measure Population) g :=
  pooled_prior_floor hs (.of_continuous hg) (pathPrior_obstruction hg h hn)

theorem pooled_diffuse_iff (hs : Vanishing S) (hg : Continuous g) :
    (∀ π : Measure Population, IsProbabilityMeasure π → NullSingletonClass π →
      VanishingRisk S.pooledFamily π g) ↔ FromMoments (Pooled S) g := by
  refine ⟨fun ha μ ν he => ?_, fun h π hp _ => (pooled_bayes_iff hs hg).mpr h π hp⟩
  by_contra hn
  have hd := pathPrior_diffuse (μ := μ) (ν := ν) fun h => hn (congrArg g h)
  exact pathPrior_obstruction hg he hn
    ((pooled_prior_iff hs (.of_continuous hg)).mp (ha _ inferInstance hd))

end Rati.SLT.DiscountProbe.FreshPanel
