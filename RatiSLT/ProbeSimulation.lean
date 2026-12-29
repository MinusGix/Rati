/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SequentialSimulation
import RatiSLT.DelayedRecovery

/-! # Selective erasure of a deterministic probe schedule

A simulator can decide whether to keep the next action based on
the history it has generated so far. It replaces each suppressed
observation by a fresh fair coin. This works simultaneously for
all real signals, with no prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {Θ : Type*} {d : ℕ → ℝ}

/-- Candidate states may specify both a probing rule and a signal. -/
def recordChannel (F : Θ → ProbePlan) (x : Θ → ℝ) (n : ℕ) : Channel Θ (Row n) ℝ :=
  ⟨fun θ => (F θ).law (x θ) n⟩

def nextChannel (F : Θ → ProbePlan) (x : Θ → ℝ) (n : ℕ) (a : Row n) :
    Channel Θ Bool ℝ :=
  ⟨fun θ => choice ((F θ).pick n a * x θ)⟩

theorem record_steps (F : Θ → ProbePlan) (x : Θ → ℝ) :
    HasSteps (recordChannel F x) (nextChannel F x) :=
  fun _ θ => (F θ).law_follow (x θ)

theorem record_refining (F : Θ → ProbePlan) (x : Θ → ℝ) :
    Channel.Refining (recordChannel F x) :=
  coherent_refining fun θ => (F θ).coherent (x θ)

theorem record_pair (H : ProbePlan) (u v : ℝ) :
    recordChannel (fun _ : Bool => H) (fun b => if b then v else u) =
      H.pairChannel u H v := by
  funext n
  ext b a
  cases b <;> rfl

def Masks (H : ProbePlan) (d : ℕ → ℝ) :=
  ∀ n a, H.pick n a = d n ∨ H.pick n a = 0

theorem Masks.dominates (h : H.Masks d) (x : Θ → ℝ) (n : ℕ) :
    (recordChannel (fun _ => fixed d) x n).BlackwellDominates
      (recordChannel (fun _ => H) x n) := by
  refine simulate_steps (record_steps _ _) (record_steps _ _) (fun i a b => ?_) n
  rcases h i b with he|he
  · simp only [nextChannel, fixed, he]
    exact Channel.BlackwellDominates.refl _
  refine ⟨⟨fun _ => choice 0⟩, ?_⟩
  ext θ c
  rw [Channel.comp_apply]
  simp only [nextChannel, he, zero_mul, ← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

theorem Masks.dominates_pair (h : H.Masks d) (u v : ℝ) (n : ℕ) :
    ((fixed d).pairChannel u (fixed d) v n).BlackwellDominates (H.pairChannel u H v n) := by
  rw [← record_pair, ← record_pair]
  exact h.dominates _ n

theorem delayed_masks (d : ℕ → ℝ) (k : ℕ) : ((fixed d).delayedStop k).Masks d := by
  intro i a
  simp only [delayedStop, fixed]
  split <;> split <;> simp

/-- A delayed stop preserves all the decision value of the original
plan as its prefix grows. This includes schedules of finite
total strength. The simulator may depend on the horizon. -/
theorem delayed_simulates (H : ProbePlan) (u v : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ n ≥ k, ∀ m,
      let G := H.delayedStop k
      (G.pairChannel u G v n).Simulates (H.pairChannel u H v m) ε := by
  filter_upwards [Channel.TwoState.simulates_future (pair_refining H u H v)
    ε he] with k hk n hn m G
  apply Channel.simulates_iff_deficiency.mpr
  have hu := Channel.simulates_iff_deficiency.mp (hk m)
  rw [← delayed_prefix] at hu
  exact (Channel.deficiency_mono (pair_refining G u G v hn)
    (Channel.BlackwellDominates.refl _)).trans hu

theorem delayed_risk_diagonal (d : ℕ → ℝ) (u v : ℝ)
    {N : ℕ → ℕ} (hn : ∀ᶠ k in atTop, k ≤ N k) :
    Channel.TwoState.RiskLimit
      (fun k => ((fixed d).delayedStop k).pairChannel u ((fixed d).delayedStop k) v (N k))
      atTop ((fixed d).residualRisk u (fixed d) v) := by
  have ht : Tendsto N atTop atTop := tendsto_atTop_mono' atTop hn tendsto_id
  intro t h
  have hr := pair_risk_limit (fixed d) u (fixed d) v h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr.comp ht) hr
  · exact Eventually.of_forall fun k => Channel.TwoState.dominates_iff_risk.mp
      ((delayed_masks d k).dominates_pair u v (N k)) t h
  filter_upwards [hn] with k hk
  have he := Channel.TwoState.dominates_iff_risk.mp
    (pair_refining ((fixed d).delayedStop k) u ((fixed d).delayedStop k) v hk) t h
  rw [delayed_prefix] at he
  exact he

theorem delayed_equivalent (d : ℕ → ℝ) (u v : ℝ)
    {N : ℕ → ℕ} (hn : ∀ᶠ k in atTop, k ≤ N k) {Y : Type*} [Fintype Y] [Nonempty Y]
    (A : Channel Bool Y ℝ) :
    Channel.LimitExperiment
      (fun k => ((fixed d).delayedStop k).pairChannel u ((fixed d).delayedStop k) v (N k)) A ↔
      Channel.LimitExperiment ((fixed d).pairChannel u (fixed d) v) A := by
  rw [(delayed_risk_diagonal _ _ _ hn).limit_iff, (pair_limit _ _ _ _).limit_iff]

end Rati.SLT.DiscountProbe.ProbePlan
