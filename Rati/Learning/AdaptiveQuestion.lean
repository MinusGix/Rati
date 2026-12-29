/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PosteriorLimit
import Rati.Learning.LabelLimit

/-! # Asking a question selected by an earlier observation

Report the first observation y together with the exact answer to
a question f(y) about the hidden state. The first observation can
itself be informative. The additional information is precisely the
conditional entropy of the answer after observing y.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Filter Set
open scoped Topology

variable {Θ Y A B : Type*} [Fintype Θ] [Fintype Y] [Fintype A] [DecidableEq A]
  [Fintype B] [Nonempty B] {π : ProbDist Θ ℝ} {K : Channel Θ Y ℝ}
  {f : Y → Θ → A} {i j : Θ} {y : Y}

def question (K : Channel Θ Y ℝ) (f : Y → Θ → A) : Channel Θ (Y × A) ℝ :=
  adaptiveChannel K (fun y => Channel.ofDet (f y))

omit [Fintype Θ] in
theorem question_apply (K : Channel Θ Y ℝ) (f : Y → Θ → A) (i : Θ) (y : Y) (a : A) :
    K.question f i (y, a) = if a = f y i then K i y else 0 := by
  simp [question, mul_ite]

omit [Fintype Θ] in
theorem question_expect (K : Channel Θ Y ℝ) (f : Y → Θ → A) (i : Θ) (g : Y × A → ℝ) :
    (K.question f i).expect g = (K i).expect (fun y => g (y, f y i)) := by
  simp [ProbDist.expect, Fintype.sum_prod_type, question_apply, ite_mul]

theorem question_reversal (f : Y → Θ → A) (hi : 0 < π i) (hy : 0 < K i y) (j : Θ) :
    (K.question f).reversal π (y, f y i) j =
      (π j * if f y i = f y j then K j y else 0) /
        ∑ k, π k * if f y i = f y k then K k y else 0 := by
  have hp : 0 < K.question f i (y, f y i) := by rwa [question_apply, ite_eq_left rfl]
  have hm : 0 < (K.question f).marginal π (y, f y i) :=
    ((K.question f).marginal π |>.nonneg _).lt_of_ne
      (Ne.symm (joint_absCont_marginal π _ i _ (mul_pos hi hp).ne'))
  rw [reversal_of_pos hm]
  simp only [posterior_apply, marginal_apply, question_apply]

theorem question_posteriorMean (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ)
    (f : Y → Θ → A) (g : (Θ → ℝ) → ℝ) :
    posteriorMean π (K.question f) g =
      ∑ i, π i * (K i).expect (fun y => g ((K.question f).reversal π (y, f y i)).prob) := by
  simp only [posteriorMean, marginal_expect_rows, question_expect]

theorem question_info (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (f : Y → Θ → A) :
    mutualInfo π (K.question f) = mutualInfo π K +
      (K.marginal π).expect (fun y => entropy ((K.reversal π y).map (f y))) := by
  rw [question, adaptive_mutualInfo_eq, expectedAdaptiveInfoGain, ProbDist.expect]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split
  · next h => rw [reversal_of_pos h, info_ofDet]
  next h => rw [(not_lt.mp h).antisymm ((K.marginal π).nonneg _), zero_mul]

theorem question_value (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (f : Y → Θ → A)
    (w : Θ → B → ℝ) :
    (K.question f).bayesValue π w =
      (K.marginal π).expect (fun y => (Channel.ofDet (f y)).bayesValue (K.reversal π y) w) := by
  simp only [bayesValue, optimum_sum, ProbDist.expect, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← finMax_mul_nonneg ((K.marginal π).nonneg _)]
  congr 1
  funext b
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [question, adaptiveChannel_apply, weighted, weighted]
  have he := reversal_bayes K π y i
  linear_combination - Channel.ofDet (R := ℝ) (f y) i a * w i b * he

end Rati.Learning.Channel
