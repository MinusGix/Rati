/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CentralMoment
import Rati.Learning.CoupledSum
import RatiSLT.MixtureEntropy

/-! # A quadratic likelihood estimate with an explicit random score

The null score has mean zero and variance J. In an experiment
at v, couple the data to a null observation. At test parameter
s the log likelihood ratio is close to s times the null score
plus J s (v - s/2). A single coupling works for all test
parameters. The error budget H adds over independent data.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ} {Z : A → ℝ}
    {J H : ℝ} {v s : unitInterval}

def logEvidence (P : unitInterval → ProbDist A ℝ) (s : unitInterval) :=
  logRatio (P 0) (P s)

def scoreError (P : unitInterval → ProbDist A ℝ) (Z : A → ℝ) (s : unitInterval)
    (x : A × A) := logEvidence P s x.2 - s.val * Z x.1

structure QuadraticScore (P : unitInterval → ProbDist A ℝ) (Z : A → ℝ) (J H : ℝ) : Prop where
  positive : ∀ v x, 0 < P v x
  budget : 0 ≤ H
  mean : (P 0).expect Z = 0
  second : (P 0).expect (fun x => Z x ^ 2) = J
  fourth : (P 0).fourthCumulant Z ≤ H
  bias : ∀ v s : unitInterval, s.val ≤ 1 / 2 →
    |(P v).expect (logEvidence P s) - J * s.val * (v.val - s.val / 2)| ≤
      H * s.val ^ 2 * (v.val + s.val)
  spread : ∀ v s : unitInterval, s.val ≤ 1 / 2 →
    (P v).centralMoment (logEvidence P s) 2 ≤ H * s.val ^ 2
  tails : ∀ v s : unitInterval, s.val ≤ 1 / 2 →
    (P v).fourthCumulant (logEvidence P s) ≤ H * s.val ^ 4
  coupled : ∀ v, ∃ c : ProbDist.Coupling (P 0) (P v), ∀ s : unitInterval, s.val ≤ 1 / 2 →
    c.law.centralMoment (scoreError P Z s) 2 ≤ H * s.val ^ 2 * (v.val + s.val ^ 2)

theorem QuadraticScore.info (h : QuadraticScore P Z J H) : 0 ≤ J :=
  (Finset.sum_nonneg fun x _ => mul_nonneg ((P 0).nonneg x) (sq_nonneg (Z x))).trans_eq h.second

theorem QuadraticScore.score_fourth (h : QuadraticScore P Z J H) :
    (P 0).expect (fun x => Z x ^ 4) ≤ H + 3 * J ^ 2 := by
  have ht := h.fourth
  rw [ProbDist.fourthCumulant, ProbDist.centered_moment h.mean, ProbDist.centered_moment h.mean,
    h.second] at ht
  exact (sub_le_iff_le_add).mp ht

theorem QuadraticScore.log_fourth (h : QuadraticScore P Z J H) (v : unitInterval)
    (hs : s.val ≤ 1 / 2) :
    (P v).centralMoment (logEvidence P s) 4 ≤ (H + 3 * H ^ 2) * s.val ^ 4 := by
  have ht := h.tails v s hs
  rw [ProbDist.fourthCumulant] at ht
  linarith only [ht, pow_le_pow_left₀ ((P v).second_nonneg _) (h.spread v s hs) 2]


theorem QuadraticScore.mono (h : QuadraticScore P Z J H) {K : ℝ} (hk : H ≤ K) :
    QuadraticScore P Z J K := by
  refine ⟨h.positive, h.budget.trans hk, h.mean, h.second, h.fourth.trans hk, ?_, ?_, ?_, ?_⟩
  · intro v s hs
    exact (h.bias v s hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) (add_nonneg v.property.1 s.property.1))
  · exact fun v s hs => (h.spread v s hs).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  · exact fun v s hs => (h.tails v s hs).trans (mul_le_mul_of_nonneg_right hk (by positivity))
  intro v
  obtain ⟨c, hc⟩ := h.coupled v
  exact ⟨c, fun s hs => (hc s hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) (add_nonneg v.property.1 (sq_nonneg _)))⟩

end Rati.SLT.Switch
