/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalTest

/-! # The best test on a reflected pair of populations

Comparing likelihoods maximizes the difference of the two
decision probabilities. In local coordinates, its slope is
twice the separation from the center.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

def pairEvidence (P : unitInterval → ProbDist A ℝ) (G m t : ℝ) (y : A) :=
  localEvidence P G (m + t) y - localEvidence P G (m + -t) y

theorem evidenceTest_max (h : ∀ y, 0 < g y ↔ q y < p y) (f : A → Bool) :
    miss p f - miss q f ≤ miss p (evidenceTest g) - miss q (evidenceTest g) := by
  rw [evidenceTest_miss, evidenceTest_miss, miss, miss]
  unfold ProbDist.expect
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [scoreStep, add_zero, h]
  split_ifs <;> linarith

theorem pairEvidence_max (hp : ∀ v y, 0 < P v y) (f : A → Bool) (G m t : ℝ) :
    let p := P (localFraction G (m + t))
    let q := P (localFraction G (m + -t))
    let g := evidenceTest (pairEvidence P G m t)
    miss p f - miss q f ≤ miss p g - miss q g := by
  apply evidenceTest_max
  intro y
  rw [pairEvidence, sub_pos, localEvidence, localEvidence, logEvidence, logEvidence,
    logRatio, logRatio, log_lt_log_iff (div_pos (hp _ _) (hp _ _))
      (div_pos (hp _ _) (hp _ _)), div_lt_div_iff_of_pos_right (hp _ _)]

theorem ScoreWindow.pair_close (h : ScoreWindow P Z K G m M) (ht : t ∈ Icc 0 M)
    (hu : |u| ≤ M) (hd : 0 < d) :
    2 * t * |miss (P (localFraction G (m + u))) (evidenceTest (pairEvidence P G m t)) -
      scoreCDF (P 0) (normScore Z G) u| ≤
        2 * t * stepBand (P 0) (normScore Z G) d u + 2 * windowError K G m M / d := by
  obtain ⟨c, hc⟩ := h.approx hu
  have ht' : |t| ≤ M := by rw [abs_of_nonneg ht.1]; exact ht.2
  apply coupled_test c (mul_nonneg (by norm_num) ht.1) hd
  rw [two_mul (windowError _ _ _ _)]
  refine le_trans ?_ (add_le_add (hc t ht') (hc (-t) (by rwa [abs_neg])))
  rw [← ProbDist.expect_add]
  refine c.law.expect_mono fun y => ?_
  let x := normScore Z G y.1
  have he : 2 * t * (x + u) =
      scoreApprox (m + u) (m + t) x - scoreApprox (m + u) (m + -t) x := by
    unfold scoreApprox
    ring
  rw [pairEvidence, he, sub_sub_sub_comm]
  exact abs_sub _ _

theorem ScoreWindow.pair_advantage (h : ScoreWindow P Z K G m M)
    (ht : t ∈ Icc 0 M) (hd : 0 < d) (f : A → Bool) :
    let X := normScore Z G
    let r := fun u => miss (P (localFraction G (m + u))) f - scoreCDF (P 0) X u
    t * (r t - r (-t)) ≤
      M * (stepBand (P 0) X d t + stepBand (P 0) X d (-t)) +
        2 * (windowError K G m M / d) := by
  have ht' : |t| ≤ M := by rw [abs_of_nonneg ht.1]; exact ht.2
  have h₁ := h.pair_close ht ht' hd
  have h₂ := h.pair_close ht (show |-t| ≤ M by rwa [abs_neg]) hd
  have h₃ := mul_le_mul_of_nonneg_left (pairEvidence_max h.score.positive f G m t) ht.1
  have hn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.1
  have hm := mul_le_mul_of_nonneg_right ht.2
    (add_nonneg (stepBand_nonneg (P 0) (normScore Z G) hd.le t)
      (stepBand_nonneg (P 0) (normScore Z G) hd.le (-t)))
  rw [mul_div_assoc] at h₁ h₂
  dsimp only at h₃ ⊢
  linarith only [h₃, hm, (mul_le_mul_of_nonneg_left (le_abs_self _) hn).trans h₁,
    (mul_le_mul_of_nonneg_left (neg_le_abs _) hn).trans h₂]

end Rati.SLT.Switch
