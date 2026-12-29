/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureLogBias

/-! # Square and fourth moments of log evidence

Only the test fraction s is restricted to the first half
of the segment. The estimates hold uniformly in the
sampling fraction v.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {p q : ProbDist A ℝ} {s v : unitInterval}

theorem mixture_log_abs (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (hs : s.val ≤ 1 / 2) (a : A) :
    |logEvidence (mixtureLaw p q) s a| ≤
      2 * s.val * |mixtureScore p q a| := by
  rw [mixtureLog_eq hp]
  simpa only [abs_mul, abs_of_nonneg s.property.1, mul_assoc] using
    log_abs_linear (score_half hp q hs a)

theorem mixture_log_square (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ)
    (v : unitInterval) (hs : s.val ≤ 1 / 2) :
    (mixtureLaw p q v).expect (fun a => logEvidence (mixtureLaw p q) s a ^ 2) ≤
      4 * scoreBudget p q * s.val ^ 2 := by
  have h := (mixtureLaw p q v).expect_mono fun a =>
    pow_le_pow_left₀ (abs_nonneg _) (mixture_log_abs hp q hs a) 2
  simp only [sq_abs, mul_pow, ProbDist.expect_const_mul] at h
  refine h.trans ?_
  exact (mul_le_mul_of_nonneg_left (mixture_square hp q v)
    (show 0 ≤ 2 ^ 2 * s.val ^ 2 by positivity)).trans_eq (by ring)

theorem mixture_log_fourth (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ)
    (v : unitInterval) (hs : s.val ≤ 1 / 2) :
    (mixtureLaw p q v).fourthCumulant (logEvidence (mixtureLaw p q) s) ≤
      256 * scoreBudget p q * s.val ^ 4 := by
  have h := (mixtureLaw p q v).expect_mono fun a =>
    pow_le_pow_left₀ (abs_nonneg _) (mixture_log_abs hp q hs a) 4
  simp only [Even.pow_abs (by decide : Even 4), mul_pow, ProbDist.expect_const_mul] at h
  refine ((mixtureLaw p q v).fourthCumulant_le _).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (mixture_fourth hp q v) (by positivity))) (by norm_num : (0 : ℝ) ≤ 16)).trans_eq ?_
  ring

theorem diagonal_error (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (hs : s.val ≤ 1 / 2) :
    p.expect (fun a => scoreError (mixtureLaw p q) (mixtureScore p q) s (a, a) ^ 2) ≤
      4 * scoreBudget p q * s.val ^ 4 := by
  have h := p.expect_mono fun a =>
    pow_le_pow_left₀ (abs_nonneg _) (log_linear (score_half hp q hs a)) 2
  have ht := mixture_fourth hp q 0
  rw [mixtureLaw_zero] at ht
  simp only [sq_abs, mul_pow, ProbDist.expect_const_mul, ← pow_mul, show 2 * 2 = 4 by decide] at h
  simp only [scoreError, mixtureLog_eq hp]
  rw [← mul_assoc] at h
  exact h.trans ((mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2 ^ 2 * s.val ^ 4 by positivity)).trans_eq (by ring))

end Rati.SLT.Switch
