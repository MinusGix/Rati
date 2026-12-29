/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.InformationBudget
import RatiSLT.FeedbackLabels

/-! # Information in a finite menu of feedback hypotheses

The expected divergence of the updated posterior from its
predecessor sums to the full information of the record. When
the stream reveals a statistic, the sum is its entropy.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {Θ A : Type*} [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]
  {F : Θ → ProbePlan} {x : Θ → ℝ} {f : Θ → A} {π : ProbDist Θ ℝ}

omit [Fintype Θ] [Nonempty Θ] in
theorem record_truncate (F : Θ → ProbePlan) (x : Θ → ℝ) (n : ℕ) :
    (Channel.ofDet (initial (Nat.le_succ n))).comp (recordChannel F x (n + 1)) =
      recordChannel F x n :=
  coherent_truncate (fun θ => (F θ).coherent (x θ)) n

omit [Nonempty Θ] in
theorem record_info_zero (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ) :
    mutualInfo π (recordChannel F x 0) = 0 := by
  let q := (fixed (fun _ => 0)).law 0 0
  have he : recordChannel F x 0 = ⟨fun _ => q⟩ := by
    ext i a
    simp only [recordChannel, law_apply, likelihood, q, Finset.univ_eq_empty,
      Finset.prod_empty]
  rw [he, mutualInfo_const_eq_zero]

/-- One update, averaged under the predictive law on records. -/
def meanUpdate (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ) (n : ℕ) :=
  let K := recordChannel F x
  ((K (n + 1)).marginal π).expect fun a =>
    klDiv ((K (n + 1)).reversal π a) ((K n).reversal π (initial (Nat.le_succ n) a))

omit [Nonempty Θ] in
theorem meanUpdate_eq (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ) (n : ℕ) :
    meanUpdate π F x n = mutualInfo π (recordChannel F x (n + 1)) -
      mutualInfo π (recordChannel F x n) := by
  have h := Channel.posterior_gain π (recordChannel F x (n + 1))
    (Channel.ofDet (initial (Nat.le_succ n)))
  rw [record_truncate] at h
  simpa [meanUpdate, ProbDist.expect, mul_ite, ite_mul] using h

omit [Nonempty Θ] in
theorem meanUpdate_series (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ) :
    HasSum (meanUpdate π F x) (Channel.infoLimit π (recordChannel F x)) := by
  have h := (record_refining F x).info_series π
  rw [record_info_zero, sub_zero] at h
  exact h.congr_fun (meanUpdate_eq π F x)

theorem meanUpdate_label (π : ProbDist Θ ℝ)
    (h : Channel.LimitExperiment (recordChannel F x) (Channel.ofDet f)) :
    HasSum (meanUpdate π F x) (entropy (π.map f)) := by
  have he := tendsto_nhds_unique ((record_refining F x).info_tendsto π) (h.label_info π)
  rw [← he]
  exact meanUpdate_series _ _ _

theorem meanUpdate_full_iff (hp : ∀ i, 0 < π i) :
    HasSum (meanUpdate π F x) (entropy π) ↔
      ∀ i j, i ≠ j → (F i).actionLaw (x i) ⟂ₘ (F j).actionLaw (x j) := by
  classical
  rw [← record_perfect_iff, Channel.perfect_iff_info hp]
  have hi := (record_refining F x).info_tendsto π
  have hs := meanUpdate_series π F x
  exact ⟨fun h => (hs.unique h) ▸ hi,
    fun h => (tendsto_nhds_unique hi h) ▸ hs⟩

omit [Fintype Θ] in
theorem record_future [Finite Θ] (F : Θ → ProbePlan) (x : Θ → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m, (recordChannel F x n).Simulates (recordChannel F x m) ε :=
  (record_refining F x).simulates_future he

omit [Fintype Θ] in
theorem delayed_menu_future [Finite Θ] (H : ProbePlan) (x : Θ → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ n ≥ k, ∀ m,
      (recordChannel (fun _ => H.delayedStop k) x n).Simulates
        (recordChannel (fun _ => H) x m) ε := by
  filter_upwards [record_future (fun _ => H) x he] with k hk n hn m
  have heq : recordChannel (fun _ => H.delayedStop k) x k =
      recordChannel (fun _ => H) x k := by
    ext i a
    exact delayed_law H k (x i) a
  have hu := hk m
  rw [← heq] at hu
  simpa only [zero_add] using
    (Channel.simulates_zero.mpr
      (record_refining (fun _ => H.delayedStop k) x hn)).trans hu

end Rati.SLT.DiscountProbe.ProbePlan
