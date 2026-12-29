/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LabelLimit
import RatiSLT.ProbeSimulation

/-! # Exactly which finite labels are recoverable from action records?

Each candidate state specifies a predictable probing rule and a
signal. We can learn the answer to a finite question precisely
when different answers always have singular stream laws.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {Θ A : Type*} [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]
  {F : Θ → ProbePlan} {x : Θ → ℝ} {f : Θ → A} {π : ProbDist Θ ℝ}

theorem actionLaw_eq_iff :
    H.actionLaw u = J.actionLaw v ↔ ∀ n, H.law u n = J.law v n := by
  constructor
  · intro h n
    ext a
    have he := (H.follows_actionLaw u).chance (fun b : Row n => b = a)
    rw [h, (J.follows_actionLaw v).chance (fun b : Row n => b = a)] at he
    simpa [ProbDist.chance, ProbDist.expect, mul_ite] using he.symm
  intro h
  apply actionLaw_unique
  intro n
  rw [← h]
  exact H.follows_actionLaw u n

theorem prefix_variation_iff :
    Tendsto (fun n => Rati.Learning.tvDist (H.law u n) (J.law v n)) atTop (𝓝 1) ↔
      H.actionLaw u ⟂ₘ J.actionLaw v := by
  refine ⟨fun h => ?_, prefix_variation⟩
  apply (pair_risk_zero_iff (t := 1 / 2) (by norm_num)).mp
  simpa only [Channel.TwoState.fair_risk, pairChannel, Bool.false_eq_true, ↓reduceIte,
    sub_self, zero_div] using (h.const_sub 1).div_const 2

theorem record_recovery_iff :
    Tendsto (fun n => (recordChannel F x n).deficiency (Channel.ofDet f)) atTop (𝓝 0) ↔
      ∀ i j, f i ≠ f j → (F i).actionLaw (x i) ⟂ₘ (F j).actionLaw (x j) := by
  rw [Channel.label_recovery_iff]
  simp only [recordChannel, prefix_variation_iff]

theorem record_hellinger_iff :
    Tendsto (fun n => (recordChannel F x n).deficiency (Channel.ofDet f)) atTop (𝓝 0) ↔
      ∀ i j, f i ≠ f j → ∀ᵐ s ∂(F i).actionLaw (x i),
        ¬ Summable ((F i).hellinger (x i) (F j) (x j) coord s) := by
  simp only [record_recovery_iff, actionLaw_singular_iff]

theorem record_limit_iff :
    Channel.LimitExperiment (recordChannel F x) (Channel.ofDet f) ↔
      (∀ i j, f i = f j → (F i).actionLaw (x i) = (F j).actionLaw (x j)) ∧
      (∀ i j, f i ≠ f j → (F i).actionLaw (x i) ⟂ₘ (F j).actionLaw (x j)) := by
  rw [(record_refining _ _).label_limit_iff]
  simp only [recordChannel, actionLaw_eq_iff, prefix_variation_iff]

theorem record_perfect_iff [DecidableEq Θ] :
    Channel.LimitExperiment (recordChannel F x) Channel.id ↔
      ∀ i j, i ≠ j → (F i).actionLaw (x i) ⟂ₘ (F j).actionLaw (x j) := by
  rw [Channel.perfect_iff_tv]
  simp only [recordChannel, prefix_variation_iff]

theorem record_entropy_iff (hp : ∀ i, 0 < π i) :
    Tendsto (fun n => condEntropy π (recordChannel F x n)) atTop (𝓝 0) ↔
      ∀ i j, i ≠ j → (F i).actionLaw (x i) ⟂ₘ (F j).actionLaw (x j) := by
  classical
  rw [← Channel.perfect_iff_condEntropy hp, record_perfect_iff]

theorem stationary_recovery_iff (hb : H.Bounded) :
    Tendsto (fun n => (recordChannel (fun _ => H) x n).deficiency (Channel.ofDet f))
      atTop (𝓝 0) ↔ ∀ i j, f i ≠ f j → x i ≠ x j ∧ H.FairGrowth := by
  rw [record_recovery_iff]
  constructor
  · intro h i j hf
    have hs := h i j hf
    have hx : x i ≠ x j := by
      intro he
      have ht := prefix_variation hs
      simp only [he, Rati.Learning.tvDist_self] at ht
      exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)
    exact ⟨hx, (stationary_singular_iff hb hx).mp hs⟩
  intro h i j hf
  exact (stationary_singular_iff hb (h i j hf).1).mpr (h i j hf).2

theorem stationary_label_limit (hb : H.Bounded) (hg : H.FairGrowth)
    (hf : ∀ i j, f i = f j ↔ x i = x j) :
    Channel.LimitExperiment (recordChannel (fun _ => H) x) (Channel.ofDet f) := by
  refine record_limit_iff.mpr ⟨fun i j he => ?_, fun i j hn => ?_⟩
  · rw [(hf i j).mp he]
  exact (stationary_singular_iff hb (mt (hf i j).mpr hn)).mpr hg

end Rati.SLT.DiscountProbe.ProbePlan
