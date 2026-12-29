/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PreferenceRecovery

/-! # Identifying the entire prior from a noisy binary transcript

Use a single schedule covering both kinds of queries. The decoder
only needs the schedule and the received bits. A common corrupted
record at upper rates adding to less than one forces equality of
the original signed priors, even across different experiments.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω Ω' : Type*} {H K : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {Y : RationalSignal → ℕ → Ω' → Bool}
  {ω : Ω} {η : Ω'}
variable {g : ℝ → ℝ}
open Rati.Learning Rati.Learning.BinaryReports Rati.Learning.DominantBlocks
variable {z : ℕ → RewardQuery} {Z : ℕ → Bool} {S : ℕ → RewardQuery}

def rewardStream (S : ℕ → RewardQuery) (H : RationalSignal → ProbePlan)
    (X : RationalSignal → ℕ → Ω → Bool) (ω : Ω) (μ : Measure ℝ) :=
  transcript S (rewardTable H X ω μ)

def MatchesReward (V : RewardQuery → Prop) (ν : Measure ℝ) : Prop :=
  MatchesCosts (V ∘ Sum.inl) ν ∧
    ∀ r > (0 : ℝ), 0 < outerMass ν r → readSigned (V ∘ Sum.inr) r = report ν r id 0

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hm : μ ProductModel.unitInterval = 1) (hn : ν ProductModel.unitInterval = 1)
  (hx : NormalRows H X ω)
include hm hn hx

theorem matchesReward_iff {V : RewardQuery → Prop} (hv : ReadsAnswers (rewardTable H X ω μ) V) :
    MatchesReward V ν ↔ μ = ν := by
  have h₁ : ReadsAnswers (queryTable H X ω μ) (V ∘ Sum.inl) := hv.subfamily Sum.inl
  have h₂ : ReadsAnswers (signedTable H X ω μ) (V ∘ Sum.inr) := hv.subfamily Sum.inr
  rw [MatchesReward, matchesCosts_iff hm hn hx.costs h₁]
  constructor
  · rintro ⟨he, hh⟩
    refine reward_law_eq hm hn he fun r hr ho => ?_
    have hv' : 0 < outerMass ν r := by
      rwa [outerMass_integral, magnitudeTail, ← he, ← magnitudeTail, ← outerMass_integral]
    exact (readSigned_eq hx hr ho h₂ (hm.trans_ne one_ne_zero)).symm.trans (hh r hr hv')
  rintro rfl
  exact ⟨rfl, fun _ hr ho => readSigned_eq hx hr ho h₂ (hm.trans_ne one_ne_zero)⟩

theorem decode_reward (hz : Function.Surjective z)
    (hf : Fits Z (rewardStream (schedule z) H X ω μ) ε) (he : ε < 1 / 2) :
    MatchesReward (affirmative z Z) ν ↔ μ = ν :=
  matchesReward_iff hm hn hx (reads_answers hz hf he)

variable (hs : DominantBlocks S) (hy : NormalRows K Y η)
include hs hy

theorem signed_stream_separation (hd : μ ≠ ν) (hε : ε < 1) :
    ∃ᶠ n in atTop, ε * n <
      errors (rewardStream S H X ω μ) (rewardStream S K Y η ν) n := by
  obtain ⟨i, hi⟩ := reward_query_separates hm hn hx hy hd
  exact frequent_errors hs hi hε

theorem signed_robust (ha : Fits Z (rewardStream S H X ω μ) p)
    (hb : Fits Z (rewardStream S K Y η ν) q) (hp : p + q < 1) : μ = ν := by
  by_contra hd
  obtain ⟨ε, h₁, h₂⟩ := exists_between hp
  exact signed_stream_separation hm hn hx hs hy hd h₂
    ((ha.combined hb h₁).mono fun _ hh => hh.not_gt)

omit hy in
theorem common_reward_iff (hp : 0 ≤ p) :
    (∃ Z, Fits Z (rewardStream S H X ω μ) p ∧ Fits Z (rewardStream S H X ω ν) p) ↔
      μ = ν ∨ 1 / 2 ≤ p := by
  constructor
  · rintro ⟨Z, ha, hb⟩
    rcases le_or_gt (1 / 2) p with hh | hh
    · exact Or.inr hh
    exact Or.inl (signed_robust hm hn hx hs hx ha hb (by linarith only [hh]))
  rintro (rfl | hh)
  · exact ⟨_, (Fits.same _).mono hp, (Fits.same _).mono hp⟩
  obtain ⟨ha, hb⟩ := half_possible (rewardStream S H X ω μ) (rewardStream S H X ω ν)
  exact ⟨_, ha.mono hh, hb.mono hh⟩

end Rati.SLT.DiscountProbe.ProbePlan
