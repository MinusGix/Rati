/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeedbackInformation

/-! # Limiting state posterior on a feedback record

Under a true state of positive prior mass, the limiting posterior
weights are the prior weights times limiting likelihood ratios,
normalized on this history. Its support consists exactly of the
positive-prior hypotheses at finite cumulative Hellinger distance.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}

theorem densityLimit_self (H : ProbePlan) (u : ℝ) (s : Stream) :
    H.densityLimit u H u s = 1 := by
  have ht : Tendsto (H.likelihoodRatio u H u coord s) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun _ => (div_self (H.law_pos u _).ne').symm
  rw [densityLimit_eq ht, ENNReal.ofReal_one]

theorem record_marginal_pos (F : Θ → ProbePlan) (x : Θ → ℝ) (hi : 0 < π i) (a : Row n) :
    0 < (recordChannel F x n).marginal π a :=
  ((recordChannel F x n).marginal π |>.nonneg a).lt_of_ne
    (Ne.symm (joint_absCont_marginal π (recordChannel F x n) i a
      (mul_pos hi ((F i).law_pos _ _)).ne'))

def recordPosterior (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (s : Stream) (n : ℕ) : ProbDist Θ ℝ :=
  (recordChannel F x n).reversal π (history coord n s)

def limitWeight (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (i : Θ) (s : Stream) (j : Θ) :=
  π j * ((F i).densityLimit (x i) (F j) (x j) s).toReal

theorem limitWeight_nonneg (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (i : Θ) (s : Stream) (j : Θ) : 0 ≤ limitWeight π F x i s j :=
  mul_nonneg (π.nonneg _) ENNReal.toReal_nonneg

theorem limitWeight_total (F : Θ → ProbePlan) (x : Θ → ℝ) (hi : 0 < π i) (s : Stream) :
    0 < ∑ j, limitWeight π F x i s j := by
  have he : limitWeight π F x i s i = π i := by
    rw [limitWeight, densityLimit_self, ENNReal.toReal_one, mul_one]
  exact (hi.trans_eq he.symm).trans_le (Finset.single_le_sum
    (fun j _ => limitWeight_nonneg π F x i s j) (Finset.mem_univ i))

def limitPosterior (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (i : Θ) (hi : 0 < π i) (s : Stream) : ProbDist Θ ℝ :=
  ProbDist.ofNonnegWeights _ (limitWeight_nonneg π F x i s) (limitWeight_total F x hi s)

theorem recordPosterior_ratio (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (i : Θ) (hi : 0 < π i) (s : Stream) (n : ℕ) (j : Θ) :
    recordPosterior π F x s n j =
      (π j * (F i).likelihoodRatio (x i) (F j) (x j) coord s n) /
        (∑ k, π k * (F i).likelihoodRatio (x i) (F k) (x k) coord s n) := by
  rw [recordPosterior, Channel.reversal_of_pos (record_marginal_pos F x hi _),
    Channel.posterior_apply, Channel.marginal_apply]
  simp only [likelihoodRatio, recordChannel, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ ((F i).law_pos _ _).ne']

theorem ae_limitWeight (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ) (i : Θ) :
    ∀ᵐ s ∂(F i).actionLaw (x i), ∀ j,
      Tendsto (fun n => π j * (F i).likelihoodRatio (x i) (F j) (x j) coord s n)
        atTop (𝓝 (limitWeight π F x i s j)) ∧
      (0 < limitWeight π F x i s j ↔
        0 < π j ∧ s ∈ (F i).overlapSet (x i) (F j) (x j)) := by
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [((F i).follows_actionLaw (x i)).ae_hellinger_limit (F j) (x j)]
    with s hs
  obtain ⟨c, hc, ht, he⟩ := hs
  rw [limitWeight, densityLimit_eq ht, ENNReal.toReal_ofReal hc]
  refine ⟨ht.const_mul _, fun h => ?_, fun h => mul_pos h.1 (he.mpr h.2)⟩
  exact ⟨pos_of_mul_pos_left h hc, he.mp (pos_of_mul_pos_right h (π.nonneg _))⟩

theorem ae_recordPosterior (F : Θ → ProbePlan) (x : Θ → ℝ) (hi : 0 < π i) :
    ∀ᵐ s ∂(F i).actionLaw (x i),
      Tendsto (fun n => (recordPosterior π F x s n).prob) atTop
        (𝓝 (limitPosterior π F x i hi s).prob) ∧
      ∀ j, 0 < limitPosterior π F x i hi s j ↔
        0 < π j ∧ s ∈ (F i).overlapSet (x i) (F j) (x j) := by
  filter_upwards [ae_limitWeight π F x i] with s hs
  have hp := limitWeight_total F x hi s
  constructor
  · apply tendsto_pi_nhds.mpr
    intro j
    simp only [recordPosterior_ratio π F x i hi]
    exact (hs j).1.div (tendsto_finsetSum Finset.univ (fun k _ => (hs k).1)) hp.ne'
  intro j
  exact (div_pos_iff_of_pos_right hp).trans (hs j).2

end Rati.SLT.DiscountProbe.ProbePlan
