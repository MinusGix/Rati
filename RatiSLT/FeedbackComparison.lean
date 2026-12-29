/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RefiningExperiments
import RatiSLT.AdaptiveTesting

/-! # Comparison of feedback experiments as decision problems

A coherent channel refines over time by forgetting the last
action. Its two-state risk profile gives both a limiting simulation
distance and a criterion for simulating every target horizon.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning

theorem coherent_truncate {Θ : Type*} {K : ∀ n, Channel Θ (Row n) ℝ}
    (h : ∀ θ, Coherent (fun n a => K n θ a)) (n : ℕ) :
    (Channel.ofDet (initial (Nat.le_succ n))).comp (K (n + 1)) = K n := by
  ext θ a
  rw [Channel.comp_apply, sum_follow]
  simp only [Channel.ofDet_apply, initial_follow, ← add_mul, (h θ).split]
  simp [mul_ite]

theorem coherent_refining {Θ : Type*} {K : ∀ n, Channel Θ (Row n) ℝ}
    (h : ∀ θ, Coherent (fun n a => K n θ a)) : Channel.Refining K :=
  Channel.refining_of_step fun n =>
    ⟨Channel.ofDet (initial (Nat.le_succ n)), coherent_truncate h n⟩

end Rati.SLT.BinaryEvidence

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Rati.Math Channel.TwoState
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

theorem pair_refining (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    Channel.Refining (H.pairChannel u J v) := by
  refine coherent_refining fun b => ?_
  cases b
  · exact H.coherent u
  exact J.coherent v

theorem pair_limit (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    RiskLimit (H.pairChannel u J v) atTop (H.residualRisk u J v) :=
  fun _ ht => H.pair_risk_limit u J v ht

theorem residualRisk_profile (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    Tent.Profile 1 (H.residualRisk u J v) :=
  (pair_limit H u J v).profile

theorem residualRisk_uniform (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    TendstoUniformlyOn (fun n => Channel.TwoState.risk (H.pairChannel u J v n) 1)
      (H.residualRisk u J v) atTop (Icc 0 1) :=
  (pair_limit H u J v).uniform

theorem residualRisk_le (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 1) (n : ℕ) :
    H.residualRisk u J v t ≤ Channel.TwoState.risk (H.pairChannel u J v n) 1 t :=
  (pair_limit H u J v).le_stage (pair_refining H u J v) ht n

theorem residualRisk_upper_iff {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ) :
    (∀ n, K.BlackwellDominates (H.pairChannel u J v n)) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, Channel.TwoState.risk K 1 t ≤ H.residualRisk u J v t :=
  (pair_limit H u J v).dominates_all_iff (pair_refining _ _ _ _) K

theorem feedback_deficiency (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (A : ProbePlan) (x : ℝ) (B : ProbePlan) (y : ℝ) :
    Tendsto (fun n => (H.pairChannel u J v n).deficiency (A.pairChannel x B y n)) atTop
      (𝓝 (Tent.maxGap 1 (H.residualRisk u J v) (A.residualRisk x B y))) :=
  (pair_limit _ _ _ _).deficiency (pair_limit _ _ _ _)

theorem feedback_simulation_iff {A B : ProbePlan} {x y : ℝ} :
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ m,
      (H.pairChannel u J v n).Simulates (A.pairChannel x B y m) ε) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, H.residualRisk u J v t ≤ A.residualRisk x B y t :=
  (pair_limit _ _ _ _).simulates_all_iff (pair_limit _ _ _ _) (pair_refining _ _ _ _)

end Rati.SLT.DiscountProbe.ProbePlan
