/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalTest

/-! # Charging a premature switch to the endpoint

Below a log likelihood ceiling, a decision costs probability
at the endpoint. Above it, the score must exceed the reference
threshold up to a small tolerance or the approximation must
have failed by at least one.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

def localCeiling (m M d : ℝ) := m ^ 2 / 2 - (m - M) * d + 1

theorem miss_truncated (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (f : A → Bool) (T : ℝ) :
    miss q f ≤ exp T * miss p f +
      q.expect (fun y => scoreStep (logRatio p q y - T) 0) := by
  unfold miss ProbDist.expect
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  dsimp only
  by_cases hh : logRatio p q y ≤ T
  · have hx := exp_le_exp.mpr hh
    rw [logRatio, exp_log (div_pos (hq y) (hp y)), div_le_iff₀ (hp y)] at hx
    unfold scoreStep
    rw [add_zero, ite_eq_right (not_lt.mpr (sub_nonpos.mpr hh)), mul_zero, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (by split <;> norm_num)
  unfold scoreStep
  rw [add_zero, ite_eq_left (sub_pos.mpr (not_le.mp hh)), mul_one]
  exact le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le
    (mul_nonneg (hp _).le (by split <;> norm_num)))
    (mul_le_of_le_one_right (hq _).le (by split <;> norm_num))

theorem ceiling_step (hd : 0 ≤ d) (ht : |t| ≤ M) (hm : M ≤ m) (x y : ℝ) :
    scoreStep (y - localCeiling m M d) 0 ≤
      scoreStep x (t + d) + |y - scoreApprox (m + t) (m + t) x| := by
  by_cases ha : 0 < x + (t + d)
  · rw [show scoreStep x (t + d) = 1 from ite_eq_left ha]
    exact (scoreStep_mem _ _).2.trans (le_add_of_nonneg_right (abs_nonneg _))
  have he : scoreApprox (m + t) (m + t) x ≤ localCeiling m M d - 1 := by
    unfold scoreApprox localCeiling
    have hx := mul_le_mul_of_nonneg_left (show x + t ≤ -d by linarith)
      (show 0 ≤ m + t by linarith [(abs_le.mp ht).1])
    linarith only [hx, mul_le_mul_of_nonneg_right (abs_le.mp ht).1 hd, sq_nonneg t]
  unfold scoreStep
  rw [ite_eq_right ha, zero_add]
  split
  · exact le_trans (by linarith) (le_abs_self _)
  exact abs_nonneg _

theorem ScoreWindow.transfer (h : ScoreWindow P Z K G m M) (ht : |t| ≤ M)
    (hd : 0 ≤ d) (f : A → Bool) :
    miss (P (localFraction G (m + t))) f - scoreCDF (P 0) (normScore Z G) t ≤
      stepBand (P 0) (normScore Z G) d t + exp (localCeiling m M d) * miss (P 0) f +
        windowError K G m M := by
  obtain ⟨c, hc⟩ := h.approx ht
  have he := c.law.expect_mono fun y =>
    ceiling_step hd ht h.center (normScore Z G y.1) (localEvidence P G (m + t) y.2)
  rw [ProbDist.expect_add,
    c.left (fun y => scoreStep (normScore Z G y) (t + d)),
    c.right (fun y => scoreStep (localEvidence P G (m + t) y - localCeiling m M d) 0)] at he
  have hx := miss_truncated (h.score.positive 0)
    (h.score.positive (localFraction G (m + t))) f (localCeiling m M d)
  have hm := scoreCDF_mono (P 0) (normScore Z G) (sub_le_self t hd)
  unfold stepBand scoreCDF
  unfold scoreCDF at hm
  unfold localEvidence logEvidence at he hc
  linarith only [he, hx, hm, hc t ht]

end Rati.SLT.Switch
