/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureLogTails

/-! # Couple the sampling law to the reference on one record

Keep the reference record with probability one minus v.
On that event the squared error is fourth order in s.
Only the refreshed part pays the second order term.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {p q : ProbDist A ℝ} {s v : unitInterval}

theorem mixtureLaw_one (p q : ProbDist A ℝ) : mixtureLaw p q 1 = q := by
  ext a
  simp [mixtureLaw]

theorem refresh_error (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (hs : s.val ≤ 1 / 2) :
    (p.prod q).expect (fun x => scoreError (mixtureLaw p q) (mixtureScore p q) s x ^ 2) ≤
      10 * scoreBudget p q * s.val ^ 2 := by
  have h₁ := mixture_log_square hp q 1 hs
  have h₂ := mixture_square hp q 0
  rw [mixtureLaw_one] at h₁
  rw [mixtureLaw_zero] at h₂
  have he (a b : ℝ) : (a - s.val * b) ^ 2 ≤ 2 * a ^ 2 + 2 * s.val ^ 2 * b ^ 2 := by
    linarith only [sq_nonneg (a + s.val * b)]
  refine ((p.prod q).expect_mono fun x =>
    he (logEvidence (mixtureLaw p q) s x.2) (mixtureScore p q x.1)).trans ?_
  simp only [ProbDist.expect_product, ProbDist.expect_add, ProbDist.expect_const_mul,
    ProbDist.expect_const]
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (sq_nonneg s.val)]

theorem coupled_error (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (v : unitInterval)
    (hs : s.val ≤ 1 / 2) :
    (ProbDist.Coupling.refresh p q v.val v.property.1 v.property.2).law.centralMoment
      (scoreError (mixtureLaw p q) (mixtureScore p q) s) 2 ≤
      256 * scoreBudget p q * s.val ^ 2 * (v.val + s.val ^ 2) := by
  refine (ProbDist.centralSecond_le _ _).trans ?_
  rw [ProbDist.Coupling.refresh_expect]
  have hh := scoreBudget_nonneg hp q
  have hu := v.property.1
  refine (add_le_add (mul_le_mul_of_nonneg_left (diagonal_error hp q hs)
    (sub_nonneg.mpr v.property.2)) (mul_le_mul_of_nonneg_left (refresh_error hp q hs) hu)).trans ?_
  linarith only [mul_nonneg hh (show 0 ≤ 252 * s.val ^ 4 + 4 * v.val * s.val ^ 4 +
    246 * v.val * s.val ^ 2 by positivity)]

end Rati.SLT.Switch
