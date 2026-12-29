/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.InformationRecovery

/-! # Information gain as a change in the state posterior

Keep a fine observation and also generate a coarse one from it.
The expected KL divergence of the fine state posterior from the
coarse one is exactly the information lost. This holds with null
observations and zero prior weights. All scores use natural logs.
-/

noncomputable section
namespace Rati.Learning.Channel
open Real (log)

variable {Θ X Y Z A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {G : Channel Y Z ℝ}
  {p q : ProbDist Y ℝ} {π : ProbDist Θ ℝ}

/-- Expected logarithmic score of reporting the distribution D(y)
after observation y. Statements about the score require support. -/
def logScore (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (D : Channel Y Θ ℝ) :=
  ∑ θ, ∑ y, π θ * K θ y * log (D y θ)

def CoversPosterior (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (D : Channel Y Θ ℝ) :=
  ∀ θ y, π θ * K θ y ≠ 0 → D y θ ≠ 0

theorem covers_reversal (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    CoversPosterior π K (K.reversal π) := by
  intro θ y h
  rw [← reversal_bayes] at h
  exact right_ne_zero_of_mul h

theorem reversal_logScore (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    logScore π K (K.reversal π) = -condEntropy π K := by
  rw [logScore, condEntropy, neg_neg]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : π θ * K θ y = 0
  · rw [h, zero_mul, zero_mul]
  have hp := ((K.marginal π).nonneg y).lt_of_ne
    (Ne.symm (joint_absCont_marginal π K θ y h))
  rw [reversal_of_pos hp, posterior_apply]

variable {D : Channel Z Θ ℝ}

theorem CoversPosterior.through (hD : CoversPosterior π (G.comp K) D)
    {y : Y} {z : Z} (h : K.marginal π y * G y z ≠ 0) :
    AbsCont (K.reversal π y) (D z) := by
  intro θ hθ
  have hp := mul_ne_zero (left_ne_zero_of_mul h) hθ
  rw [reversal_bayes] at hp
  exact hD θ z (mul_ne_zero (left_ne_zero_of_mul hp)
    (joint_absCont_marginal (K θ) G y z (mul_ne_zero (right_ne_zero_of_mul hp)
      (right_ne_zero_of_mul h))))

/-- Log score regret against the fine posterior, with an arbitrary
forecast based on the coarse observation. -/
theorem posterior_regret (hD : CoversPosterior π (G.comp K) D) :
    (∑ y, ∑ z, K.marginal π y * G y z * klDiv (K.reversal π y) (D z)) =
      -condEntropy π K - logScore π (G.comp K) D := by
  have he (y : Y) (z : Z) (θ : Θ) :
      K.marginal π y * G y z *
        (K.reversal π y θ * log (K.reversal π y θ / D z θ)) =
        (π θ * K θ y * log (K.reversal π y θ)) * G y z -
          π θ * (K θ y * G y z) * log (D z θ) := by
    rw [← mul_assoc,
      mul_right_comm (K.marginal π y), reversal_bayes]
    by_cases h : π θ * K θ y * G y z = 0
    · rw [mul_right_comm (π θ * K θ y) (log _), ← mul_assoc (π θ) (K θ y) (G y z), h]
      simp only [zero_mul, sub_zero]
    have hp := left_ne_zero_of_mul h
    have hq := joint_absCont_marginal (K θ) G y z
      (mul_ne_zero (right_ne_zero_of_mul hp) (right_ne_zero_of_mul h))
    rw [Real.log_div (covers_reversal π K θ y hp)
      (hD θ z (mul_ne_zero (left_ne_zero_of_mul hp) hq))]
    ring
  rw [← reversal_logScore]
  simp only [klDiv, Finset.mul_sum, he, Finset.sum_sub_distrib]
  congr 1
  · rw [logScore]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Z)) (t := Finset.univ (α := Θ))]
    simp only [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
    rw [Finset.sum_comm]
  rw [logScore]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Z)) (t := Finset.univ (α := Θ))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.sum_comm]
  simp only [comp_apply, Finset.mul_sum, Finset.sum_mul]

theorem posterior_gain (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    (∑ y, ∑ z, K.marginal π y * G y z *
      klDiv (K.reversal π y) ((G.comp K).reversal π z)) =
      mutualInfo π K - mutualInfo π (G.comp K) := by
  rw [posterior_regret (covers_reversal π (G.comp K)), reversal_logScore, mutualInfo,
    mutualInfo]
  ring

theorem posterior_gain_nonneg (hD : CoversPosterior π (G.comp K) D) (y : Y) (z : Z) :
    0 ≤ K.marginal π y * G y z * klDiv (K.reversal π y) (D z) := by
  by_cases h : K.marginal π y * G y z = 0
  · rw [h, zero_mul]
  exact mul_nonneg (mul_nonneg ((K.marginal π).nonneg _) ((G y).nonneg _))
    (klDiv_nonneg (hD.through h))

theorem logScore_le (hD : CoversPosterior π (G.comp K) D) :
    logScore π (G.comp K) D ≤ -condEntropy π K := by
  rw [← sub_nonneg, ← posterior_regret hD]
  exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
    posterior_gain_nonneg hD y z

theorem posterior_tv_bound (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    2 * (∑ y, ∑ z, K.marginal π y * G y z *
      tvDist (K.reversal π y) ((G.comp K).reversal π z) ^ 2) ≤
      mutualInfo π K - mutualInfo π (G.comp K) := by
  rw [← posterior_gain]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
  rw [mul_left_comm 2]
  by_cases h : K.marginal π y * G y z = 0
  · rw [h, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left
    (pinsker_ineq _ _ ((covers_reversal π (G.comp K)).through h))
    (mul_nonneg ((K.marginal π).nonneg _) ((G y).nonneg _))

theorem preserves_info_iff (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    mutualInfo π K = mutualInfo π (G.comp K) ↔
      ∀ y z, K.marginal π y * G y z ≠ 0 →
        K.reversal π y = (G.comp K).reversal π z := by
  have hd := covers_reversal π (G.comp K)
  have hn := posterior_gain_nonneg hd
  rw [← sub_eq_zero, ← posterior_gain, Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => Finset.sum_nonneg fun z _ => hn y z)]
  constructor
  · intro h y z hz
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hn y z)).mp
      (h y (Finset.mem_univ y)) z (Finset.mem_univ z)
    exact (klDiv_eq_zero_iff (hd.through hz)).mp ((mul_eq_zero.mp he).resolve_left hz)
  intro h y _
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : K.marginal π y * G y z = 0
  · rw [hz, zero_mul]
  rw [(klDiv_eq_zero_iff (hd.through hz)).mpr (h y z hz), mul_zero]

end Rati.Learning.Channel
