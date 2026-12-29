/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PreferenceStream

/-! # Pathwise recovery for every normalized reward prior

A single almost-sure event covers every listing of the two types of
queries, every prior, and all allowed errors in the recorded choices.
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

def RecoversRewards (H : RationalSignal → ProbePlan)
    (X : RationalSignal → ℕ → Ω → Bool) (ω : Ω) : Prop :=
  ∀ z : ℕ → RewardQuery, Function.Surjective z →
    ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ ProductModel.unitInterval = 1 → ν ProductModel.unitInterval = 1 →
        ∀ ε ≥ (0 : ℝ),
          let stream := rewardStream (schedule z) H X ω
          (ε < 1 / 2 → ∀ Z, Fits Z (stream μ) ε →
            (MatchesReward (affirmative z Z) ν ↔ μ = ν)) ∧
          ((∃ Z, Fits Z (stream μ) ε ∧ Fits Z (stream ν) ε) ↔ μ = ν ∨ 1 / 2 ≤ ε)

theorem NormalRows.recovers (h : NormalRows H X ω) : RecoversRewards H X ω := by
  intro z hz μ ν hi hj hm hn ε hε
  exact ⟨fun he _ hf => decode_reward hm hn h hz hf he,
    common_reward_iff hm hn h (of_surjective hz) hε⟩

theorem ae_recovers_rewards [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : ∀ q, Follows P (H q) (signalValue q) (X q)) (hb : ∀ q, (H q).Bounded) :
    ∀ᵐ ω ∂P, (∀ q, (H q).Growing (X q) ω) → RecoversRewards H X ω := by
  filter_upwards [ae_normal_rows hx hb] with ω hh hg
  exact (hh hg).recovers

end Rati.SLT.DiscountProbe.ProbePlan
