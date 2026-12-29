/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledPosterior
import RatiSLT.BayesFeatures

/-!
# Experiments with exactly the same observable moments

For raw panels, compressed panels and fixed two-action questions
we need just two facts. Each listed moment is uniformly estimable.
Each pair that agrees on the list retains some common mass at
every horizon. These two facts give both the global continuous
decision criterion and the prior-specific measurable one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments
open scoped ENNReal Topology

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]
    {P : ∀ n, LawFamily Population (A n)} {J : ℕ → Prop}
    {D : Type*} [MetricSpace D] {F : Population → D} {μ ν : Population}
    {g : Population → ℝ} {π : Measure Population} [IsProbabilityMeasure π]

def orderFeatures (J : ℕ → Prop) (j : {k : ℕ // 0 < k ∧ J k}) := moment j.val

structure MomentArchive (P : ∀ n, LawFamily Population (A n)) (J : ℕ → Prop) : Prop where
  read : ∀ k, 0 < k → J k → Estimable (fun i => (P i).law) (moment k)
  overlap : OverlapWithin P (orderFeatures J)

theorem order_features_iff (π : Measure Population) (J : ℕ → Prop) (g : Population → ℝ) :
    AEDetermined π (orderFeatures J) g ↔
      ∃ s : Set Population, MeasurableSet s ∧ π sᶜ = 0 ∧
        ∀ μ ∈ s, ∀ ν ∈ s,
          (∀ j, 0 < j → J j → moment j μ = moment j ν) → g μ = g ν := by
  constructor
  · rintro ⟨s, hs, hp, h⟩
    exact ⟨s, hs, hp, fun μ hm ν hn he =>
      h μ hm ν hn fun j => he _ j.property.1 j.property.2⟩
  rintro ⟨s, hs, hp, h⟩
  exact ⟨s, hs, hp, fun μ hm ν hn he => h μ hm ν hn fun j hj hp' => he ⟨j, hj, hp'⟩⟩

namespace MomentArchive

theorem pair_iff (h : MomentArchive P J) :
    Tendsto (fun n => 1 - tvDist ((P n).law μ) ((P n).law ν)) atTop (𝓝 0) ↔
    ∃ k, 0 < k ∧ J k ∧ moment k μ ≠ moment k ν := by
  constructor
  · intro ht
    by_contra! he
    obtain ⟨c, hc, hu⟩ := h.overlap μ ν fun j => he _ j.property.1 j.property.2
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const hc).exists
    exact hn.not_ge (hu n)
  rintro ⟨k, hk, ha, hn⟩
  obtain ⟨_, hu⟩ := h.read k hk ha
  exact hu.consistent.separates (dist_pos.mpr hn)

omit [MetricSpace D] in
theorem separates_iff (h : MomentArchive P J) :
    Separates (fun i => (P i).law) F ↔ FromMoments J F := by
  constructor
  · intro hs μ ν he
    by_contra hn
    obtain ⟨k, hk, ha, hd⟩ := h.pair_iff.mp (hs μ ν hn)
    exact hd (he k hk ha)
  intro ha μ ν hn
  apply h.pair_iff.mpr
  by_contra! he
  exact hn (ha μ ν he)

theorem estimable_iff (h : MomentArchive P J) (hf : Continuous F) :
    Estimable (fun i => (P i).law) F ↔ FromMoments J F := by
  refine ⟨fun ⟨_, hu⟩ => h.separates_iff.mp hu.consistent.pairwise, fun ha => ?_⟩
  have : Nonempty Population := ⟨neutral⟩
  refine Estimable.of_tests (g := orderFeatures J)
    (fun _ => continuous_moment _) (fun j => h.read _ j.property.1 j.property.2) hf ?_
  exact fun μ ν he => ha μ ν fun j hj h' => he ⟨j, hj, h'⟩

theorem consistent_iff (h : MomentArchive P J) (hf : Continuous F) :
    (∃ R, Consistent (fun i => (P i).law) F R) ↔ FromMoments J F := by
  refine ⟨fun ⟨_, hc⟩ => h.separates_iff.mp hc.pairwise, fun ha => ?_⟩
  obtain ⟨_, hu⟩ := (h.estimable_iff hf).mpr ha
  exact ⟨_, hu.consistent⟩

theorem lists_iff (h : MomentArchive P J) :
    (∀ e : ℕ → Population, ∃ R,
      Consistent (fun i j => (P i).law (e j)) (F ∘ e) R) ↔ FromMoments J F :=
  separates_iff_lists.symm.trans h.separates_iff

theorem prior_iff (h : MomentArchive P J) (hg : BoundedReport g) :
    VanishingRisk P π g ↔ AEDetermined π (orderFeatures J) g :=
  vanishingRisk_iff_determined h.overlap hg
    (fun _ => continuous_moment _) (fun j => h.read _ j.property.1 j.property.2)

theorem prior_floor (h : MomentArchive P J) (hg : BoundedReport g)
    (hn : ¬ AEDetermined π (orderFeatures J) g) :
    ∃ c > 0, ∀ n, c ≤ (P n).bayesLoss π g :=
  h.overlap.floor hg hn

theorem draw_iff (h : MomentArchive P J) (hg : BoundedReport g) :
    Tendsto (fun n => PosteriorRisk.drawRisk π univ g (P n).law) atTop (𝓝 0) ↔
      AEDetermined π (orderFeatures J) g :=
  (drawRisk_vanishes_iff hg).trans (h.prior_iff hg)

end MomentArchive

end Rati.SLT.DiscountProbe.FreshPanel
