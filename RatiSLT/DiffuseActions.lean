/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledActions
import RatiSLT.PooledDiffuse

/-! # Atomless witnesses for continuous action losses

Move one counterexample per action toward the same auxiliary
population. At every fixed mixing weight all pooled moments agree
across the alternatives. A finite mixture of segment priors keeps
these simultaneous alternatives at almost every weight.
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

theorem infinite_population : Infinite Population := by
  let x (t : unitInterval) : Signal :=
    ⟨t.val, (by linarith [t.property.1]), t.property.2⟩
  let y (t : unitInterval) : Population := ⟨Measure.dirac (x t), inferInstance⟩
  have h (t : unitInterval) : moment 1 (y t) = t.val := by
    simp [moment, populationMean, y, power, x]
  have : Infinite unitInterval := (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
  refine Infinite.of_injective y fun s t he => Subtype.ext ?_
  rw [← h, ← h, he]

def pathMixture (y : B → Population) (ν : Population) :=
  averagePrior (fun b => pathPrior (y b) ν)

theorem pathMixture_diffuse {y : B → Population} (hv : ν ∉ range y) :
    NullSingletonClass (pathMixture y ν : Measure Population) :=
  averagePrior_diffuse fun a => pathPrior_diffuse fun ha => hv ⟨a, ha⟩

variable {J : ℕ → Prop}

theorem path_order_obstruction {y : B → Population}
    (hl : ∀ a, Continuous (fun μ => L μ a))
    (he : ∀ a j, orderFeatures J j μ = orderFeatures J j (y a))
    (hb : ∀ a, L (y a) a ≠ 0) (ν : Population) :
    ¬ AECommonAction (pathMixture y ν : Measure Population) (orderFeatures J) L := by
  rintro ⟨s, hs, hp, hc⟩
  have ha : ∀ᵐ t ∂(volume : Measure unitInterval), ∀ a, path (y a) ν t ∈ s := by
    refine ae_all_iff.mpr fun a => ?_
    have hm : (pathPrior (y a) ν : Measure Population) sᶜ = 0 := averagePrior_null.mp hp a
    rw [pathPrior, ProbabilityMeasure.map_apply' _ (continuous_path _ _).measurable.aemeasurable
      hs.compl] at hm
    exact ae_iff.mpr hm
  have hn : ∀ᶠ t in 𝓝 (0 : unitInterval), ∀ a, L (path (y a) ν t) a ≠ 0 := by
    refine eventually_all.mpr fun a => ?_
    have hz : path (y a) ν 0 = y a := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [path, populationMix]
    exact ((hl a).comp (continuous_path (y a) ν)).continuousAt.eventually
      (eventually_ne_nhds (by simpa only [Function.comp_apply, hz] using hb a))
  have : (volume : Measure unitInterval).IsOpenPosMeasure := Math.unitInterval_full_support
  refine (Measure.measure_pos_of_mem_nhds volume hn).ne' (measure_mono_null ?_ (ae_iff.mp ha))
  intro t ht ht'
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨a, ha⟩ := hc _ (ht' b)
  apply ht a
  apply ha _ (ht' a)
  intro j
  have hh : moment j.val (y b) = moment j.val (y a) := (he b j).symm.trans (he a j)
  rw [orderFeatures, path_moment, path_moment, hh]

omit [Fintype B] in
theorem diffuse_order_obstruction [Finite B] (hl : ∀ a, Continuous (fun μ => L μ a))
    (hn : ¬ CommonActionOn (orderFeatures J) L univ) :
    ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      ¬ AECommonAction (π : Measure Population) (orderFeatures J) L := by
  let _ := Fintype.ofFinite B
  unfold CommonActionOn at hn
  push Not at hn
  obtain ⟨μ, _, h⟩ := hn
  choose y _ he hb using h
  have := infinite_population
  obtain ⟨ν, hv⟩ := (finite_range y).exists_notMem
  exact ⟨pathMixture y ν, pathMixture_diffuse hv, path_order_obstruction hl he hb ν⟩

theorem ActionArchive.diffuse_iff {A : ℕ → Type*} [∀ n, Fintype (A n)]
    {P : ∀ n, LawFamily Population (A n)} (ha : ActionArchive P J)
    (hl : ∀ a, Continuous (fun μ => L μ a)) (hn : ∀ μ a, 0 ≤ L μ a) :
    (∀ π : Measure Population, IsProbabilityMeasure π → NullSingletonClass π →
      LearnsActions P π L) ↔ CommonActionOn (orderFeatures J) L univ := by
  have hb := BoundedLoss.of_continuous hl hn
  refine ⟨fun h => ?_, fun h π hp _ => (ha.all_priors_iff hb).mpr h π hp⟩
  by_contra hc
  obtain ⟨π, hd, he⟩ := diffuse_order_obstruction hl hc
  exact he ((ha.prior_iff hb).mp (h _ inferInstance hd))

theorem pathMixture_obstruction {y : B → Population}
    (hl : ∀ a, Continuous (fun μ => L μ a))
    (he : ∀ a j, S.features j μ = S.features j (y a))
    (hb : ∀ a, L (y a) a ≠ 0) (ν : Population) :
    ¬ AECommonAction (pathMixture y ν : Measure Population) S.features L :=
  path_order_obstruction (J := Pooled S) hl he hb ν

omit [Fintype B] in
theorem diffuse_action_obstruction [Finite B] (hl : ∀ a, Continuous (fun μ => L μ a))
    (hn : ¬ CommonActionOn S.features L univ) :
    ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      ¬ AECommonAction (π : Measure Population) S.features L :=
  diffuse_order_obstruction (J := Pooled S) hl hn

theorem pooled_diffuse_action_iff (hs : Vanishing S)
    (hl : ∀ a, Continuous (fun μ => L μ a)) (hn : ∀ μ a, 0 ≤ L μ a) :
    (∀ π : Measure Population, IsProbabilityMeasure π → NullSingletonClass π →
      LearnsActions S.pooledFamily π L) ↔ CommonActionOn S.features L univ :=
  (pooled_action_archive hs).diffuse_iff hl hn

end Rati.SLT.DiscountProbe.FreshPanel
