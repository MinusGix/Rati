/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ActionWitness
import Rati.Learning.AccumulatedExperiments

/-! # Worst Bayes risk as the history grows

For an increasing sequence of finite experiments the optimal risk
decreases under every prior. With compact hypotheses and continuous
likelihoods and losses, a single fixed prior attains the limiting
worst risk, even if the worst prior at each stage is allowed to vary.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W B : Type*} [MeasurableSpace W] [Fintype B] [Nonempty B]
    {π : Measure W} [IsProbabilityMeasure π] {L : W → B → ℝ}
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : ∀ i, LawFamily W (A i)}
    {Y : Type*} [Fintype Y]

def worstRisk (Q : LawFamily W Y) (L : W → B → ℝ) : ℝ :=
  ⨆ ρ : ProbabilityMeasure W, Q.optimalRisk (ρ : Measure W) L

def limitingRisk (P : ∀ n, LawFamily W (A n)) (L : W → B → ℝ) : ℝ :=
  ⨅ n, (P n).worstRisk L

theorem optimalRisk_nonneg (Q : LawFamily W Y) (hl : BoundedLoss L) (π : Measure W) :
    0 ≤ Q.optimalRisk π L := Q.policyRisk_nonneg hl.nonneg _

theorem le_worstRisk (Q : LawFamily W Y) (hl : BoundedLoss L) (π : Measure W)
    [IsProbabilityMeasure π] : Q.optimalRisk π L ≤ Q.worstRisk L := by
  obtain ⟨M, _, hb⟩ := hl.bound
  refine le_ciSup (f := fun ρ : ProbabilityMeasure W => Q.optimalRisk (ρ : Measure W) L)
    ⟨M, ?_⟩ ⟨π, inferInstance⟩
  rintro _ ⟨ρ, rfl⟩
  let d := Q.posteriorAction (ρ : Measure W) L
  have h := integral_mono (Q.actionLoss_integrable (π := (ρ : Measure W)) hl d)
    (integrable_const M) (fun w =>
      ((Q.law w).expect_mono (g := fun _ => M) (fun _ => hb _ _)).trans_eq
        ((Q.law w).expect_const _))
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

variable [Nonempty (ProbabilityMeasure W)]

theorem worstRisk_nonneg (Q : LawFamily W Y) (hl : BoundedLoss L) : 0 ≤ Q.worstRisk L := by
  obtain ⟨ρ⟩ := ‹Nonempty (ProbabilityMeasure W)›
  exact (Q.optimalRisk_nonneg hl _).trans (Q.le_worstRisk hl (ρ : Measure W))

theorem limitingRisk_le (P : ∀ n, LawFamily W (A n)) (hl : BoundedLoss L) (n : ℕ) :
    limitingRisk P L ≤ (P n).worstRisk L :=
  ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact (P i).worstRisk_nonneg hl⟩ n

theorem worstRisk_limit (hl : BoundedLoss L)
    (hm : ∀ ρ : ProbabilityMeasure W, Antitone fun n => (P n).optimalRisk (ρ : Measure W) L) :
    Tendsto (fun n => (P n).worstRisk L) atTop (𝓝 (limitingRisk P L)) := by
  have ha : Antitone (fun n => (P n).worstRisk L) := by
    intro n m hn
    exact ciSup_le fun ρ => (hm ρ hn).trans ((P n).le_worstRisk hl (ρ : Measure W))
  exact tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨i, rfl⟩; exact (P i).worstRisk_nonneg hl⟩

variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]

omit [Nonempty (ProbabilityMeasure W)] in
theorem continuous_optimalRisk (Q : LawFamily W Y)
    (hq : ∀ y, Continuous (fun w => Q.law w y))
    (hc : ∀ a, Continuous (fun w => L w a)) (hn : ∀ w a, 0 ≤ L w a) :
    Continuous (fun ρ : ProbabilityMeasure W => Q.optimalRisk (ρ : Measure W) L) := by
  classical
  have h (d : Y → B) : Continuous (fun ρ : ProbabilityMeasure W =>
      Q.policyRisk (ρ : Measure W) L d) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_finsetSum _ fun y _ =>
        (hq y).mul (hc (d y))⟩)
  have hl := BoundedLoss.of_continuous hc hn
  have he (ρ : ProbabilityMeasure W) : Q.optimalRisk (ρ : Measure W) L =
      finMin (fun d => Q.policyRisk (ρ : Measure W) L d) :=
    le_antisymm (le_finMin_iff.mpr fun d => Q.optimalRisk_le hl d)
      (finMin_le _ (Q.posteriorAction _ _))
  simp_rw [he]
  exact Continuous.finset_inf'_apply (f := fun d (ρ : ProbabilityMeasure W) =>
    Q.policyRisk (ρ : Measure W) L d) Finset.univ_nonempty (fun d _ => h d)

variable [CompactSpace (ProbabilityMeasure W)]

theorem fixed_worst_prior (hq : ∀ n y, Continuous (fun w => (P n).law w y))
    (hc : ∀ a, Continuous (fun w => L w a)) (hn : ∀ w a, 0 ≤ L w a)
    (hm : ∀ ρ : ProbabilityMeasure W, Antitone fun n => (P n).optimalRisk (ρ : Measure W) L) :
    ∃ ρ : ProbabilityMeasure W,
      (∀ n, limitingRisk P L ≤ (P n).optimalRisk (ρ : Measure W) L) ∧
      Tendsto (fun n => (P n).optimalRisk (ρ : Measure W) L) atTop (𝓝 (limitingRisk P L)) := by
  have hl := BoundedLoss.of_continuous hc hn
  let K (n : ℕ) := {ρ : ProbabilityMeasure W |
    limitingRisk P L ≤ (P n).optimalRisk (ρ : Measure W) L}
  have h (n) := (P n).continuous_optimalRisk (hq n) hc hn
  have ht (n) : K (n + 1) ⊆ K n := fun ρ hr => le_trans hr (hm ρ (Nat.le_succ _))
  have hk (n) : IsClosed (K n) := isClosed_le continuous_const (h n)
  have ha (n) : (K n).Nonempty := by
    obtain ⟨ρ, _, he⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (h n).continuousOn
    exact ⟨ρ, (limitingRisk_le P hl n).trans (ciSup_le fun _ => he (mem_univ _))⟩
  obtain ⟨ρ, hρ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ ht ha (hk 0).isCompact hk
  have hb (n) : limitingRisk P L ≤ (P n).optimalRisk (ρ : Measure W) L := mem_iInter.mp hρ n
  exact ⟨ρ, hb, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (worstRisk_limit hl hm) hb (fun n => (P n).le_worstRisk hl _)⟩

end Rati.SLT.LawFamily
