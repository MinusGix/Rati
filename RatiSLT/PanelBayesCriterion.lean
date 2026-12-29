/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DiffuseRisk
import RatiSLT.PanelPosterior

/-! # Which continuous decisions do Bayesian learners recover?

The same moments characterize uniform estimation and vanishing
Bayes loss under every prior. Restriction to atomless priors leaves
this result unchanged. Restriction to countably supported priors
can change it, as shown by the separate testable-order criterion.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Population → ℝ}
variable {l r : ℝ} {π ρ : ProbabilityMeasure Population}
open Experiments

/-- This quantifies over fixed priors. No uniformity over that
class in the convergence of the risk is required. -/
def DiffuseLearning (S : Schedule) (g : Population → ℝ) : Prop :=
  ∀ π : Measure Population, IsProbabilityMeasure π → NullSingletonClass π →
    VanishingRisk S.family π g

theorem DiffuseLearning.pair (hd : DiffuseLearning S g) (hs : Vanishing S)
    (hg : Continuous g) (hk : 0 < k) (ha : MatchBelow k μ ν) (hn : g μ < g ν) :
    Separated S μ ν ∧ ∀ᶠ i in atTop, k ≤ S.m i := by
  obtain ⟨l, hl, hl'⟩ := exists_between hn
  obtain ⟨r, hlr, hr⟩ := exists_between hl'
  obtain ⟨π, hπ, htest, hshort⟩ := ha.diffuse_lower hk hs hg hl hlr hr
  have ht : Tendsto (fun i => (S.family i).bayesLoss (π : Measure Population) g) atTop (𝓝 0) :=
    hd _ inferInstance hπ
  have hp : 0 < (r - l) ^ 2 / 4 := by have := sub_pos.mpr hlr; positivity
  constructor
  · have hu := ht.div_const ((r - l) ^ 2 / 4)
    rw [zero_div] at hu
    refine squeeze_zero (fun _ => sub_nonneg.mpr (tvDist_le_one _ _))
      (fun i => (le_div_iff₀ hp).mpr ?_) hu
    rw [mul_comm]
    exact htest i
  filter_upwards [hshort _ (half_lt_self hp), ht.eventually (gt_mem_nhds (half_pos hp))]
    with i hi hi'
  exact le_of_not_gt fun h => hi'.not_ge (hi h)

theorem DiffuseLearning.distinguishes (hd : DiffuseLearning S g) (hs : Vanishing S)
    (hg : Continuous g) (hk : 0 < k) (ha : MatchBelow k μ ν) (hn : g μ ≠ g ν) :
    Separated S μ ν ∧ ∀ᶠ i in atTop, k ≤ S.m i := by
  rcases hn.lt_or_gt with hl | hr
  · exact hd.pair hs hg hk ha hl
  obtain ⟨he, hm⟩ := hd.pair hs hg hk (fun j hj => (ha j hj).symm) hr
  exact ⟨(show Tendsto _ _ _ from he).congr fun i => by rw [tvDist_symm], hm⟩

theorem DiffuseLearning.separates (hd : DiffuseLearning S g) (hs : Vanishing S)
    (hg : Continuous g) : Separates S.experiments g := by
  intro μ ν hn
  obtain ⟨k, hk, ha, _⟩ := first_difference fun he => hn (congrArg _ he)
  exact (hd.distinguishes hs hg hk ha hn).1

theorem diffuse_iff_available (hs : Vanishing S) (hg : Continuous g) :
    DiffuseLearning S g ↔ FromMoments (Available S) g := by
  refine ⟨fun h => fromMoments_of_separation ?_, fun h π hp _ => bayes_of_available hs hg h⟩
  intro k μ ν hk ha hn
  have hm := (h.distinguishes hs hg hk ha hn).2
  exact ⟨hm, necessary_of_separation hs (hm.mono fun _ h => hk.trans_le h)
    (h.separates hs hg) hg ha hn⟩

theorem bayes_iff_available (hs : Vanishing S) (hg : Continuous g) :
    (∀ π : Measure Population, IsProbabilityMeasure π → VanishingRisk S.family π g) ↔
      FromMoments (Available S) g :=
  ⟨fun h => (diffuse_iff_available hs hg).mp fun π hπ _ => h π hπ,
    fun h _ _ => bayes_of_available hs hg h⟩

theorem moment_bayes_iff (hs : Vanishing S) (hk : 0 < k) :
    (∀ π : Measure Population, IsProbabilityMeasure π → VanishingRisk S.family π (moment k)) ↔
      Available S k :=
  (bayes_iff_available hs (continuous_moment k)).trans
    ((consistent_iff_available hs (continuous_moment k)).symm.trans
      (available_iff_consistent_moment hs hk).symm)

theorem bayes_iff_uniform (hs : Vanishing S) (hg : Continuous g) :
    (∀ π : Measure Population, IsProbabilityMeasure π → VanishingRisk S.family π g) ↔
      Estimable S.experiments g :=
  (bayes_iff_available hs hg).trans (estimable_iff_available hs hg).symm

end Rati.SLT.DiscountProbe.FreshPanel
