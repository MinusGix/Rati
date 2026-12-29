/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureScore

/-! # One integrable envelope for scores from every mixture

The excess fifth likelihood moment controls the second
through fourth moments of the score under either endpoint
and every intermediate law. Subtracting the linear term
makes the envelope vanish quadratically at ratio one.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {p q : ProbDist A ℝ} {s v : unitInterval}

def scoreBudget (p q : ProbDist A ℝ) := ratioMoment p q 5 - 1

theorem fifth_envelope {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * ((x - 1) ^ 2 + (x - 1) ^ 4) ≤ x ^ 5 - 5 * x + 4 := by
  linarith only [mul_nonneg (sq_nonneg (x - 1))
    (show 0 ≤ 3 * x ^ 2 + 3 * x + 2 by positivity)]

theorem ratio_mean (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) :
    p.expect (fun a => q a / p a) = 1 := by
  exact (Finset.sum_congr rfl fun a _ => mul_div_cancel₀ _ (hp a).ne').trans q.sum_eq_one

theorem mixture_envelope (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (v : unitInterval) :
    (mixtureLaw p q v).expect (fun a =>
      mixtureScore p q a ^ 2 + mixtureScore p q a ^ 4) ≤ scoreBudget p q := by
  rw [mixtureLaw_expect hp]
  have he (a) := fifth_envelope (div_nonneg (q.nonneg a) (hp a).le)
  have ht := p.expect_mono he
  rw [ProbDist.expect_add, ProbDist.expect_sub, ProbDist.expect_const_mul,
    ProbDist.expect_const, ratio_mean hp] at ht
  refine le_trans (p.expect_mono ?_) (ht.trans_eq ?_)
  · intro a
    apply mul_le_mul_of_nonneg_right _ (by unfold mixtureScore; positivity)
    unfold mixtureScore
    linarith only [v.property.1, mul_le_of_le_one_left
      (div_nonneg (q.nonneg a) (hp a).le) v.property.2]
  unfold scoreBudget ratioMoment
  ring

theorem scoreBudget_nonneg (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) :
    0 ≤ scoreBudget p q :=
  (Finset.sum_nonneg fun x _ => mul_nonneg ((mixtureLaw p q 0).nonneg x)
    (show 0 ≤ mixtureScore p q x ^ 2 + mixtureScore p q x ^ 4 by positivity)).trans
      (mixture_envelope hp q 0)

theorem mixture_moment (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ)
    (v : unitInterval) {f : ℝ → ℝ} (h : ∀ r, f r ≤ r ^ 2 + r ^ 4) :
    (mixtureLaw p q v).expect (fun a => f (mixtureScore p q a)) ≤ scoreBudget p q :=
  ((mixtureLaw p q v).expect_mono fun _ => h _).trans (mixture_envelope hp q v)

end Rati.SLT.Switch
