/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreNeighborhood
import RatiSLT.CoupledTest

/-! # An observable candidate test at the center of the interval

The test uses a single likelihood ratio against the endpoint.
It spends exponentially little at the endpoint and has the
local risk of a random threshold.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

def localTest (P : unitInterval → ProbDist A ℝ) (G m : ℝ) :=
  evidenceTest (fun y => localEvidence P G m y - m ^ 2 / 2)

theorem localTest_endpoint (hp : ∀ v y, 0 < P v y) (G m : ℝ) :
    miss (P 0) (localTest P G m) ≤ exp (-(m ^ 2 / 2)) := by
  let v := localFraction G m
  rw [localTest, evidenceTest_miss, ProbDist.expect, ← mul_one (exp _),
    ← (P v).sum_eq_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  unfold scoreStep
  split
  next h =>
    have hu : m ^ 2 / 2 ≤ logRatio (P 0) (P v) y := by
      change 0 < logRatio (P 0) (P v) y - m ^ 2 / 2 + 0 at h
      linarith
    have he := exp_le_exp.mpr hu
    rw [logRatio, exp_log (div_pos (hp v y) (hp 0 y)), le_div_iff₀ (hp 0 y)] at he
    rw [mul_one, exp_neg, le_inv_mul_iff₀ (exp_pos _)]
    exact he
  rw [mul_zero]
  exact mul_nonneg (exp_pos _).le (hp _ _).le

theorem ScoreWindow.local_close (h : ScoreWindow P Z K G m M) (ht : |t| ≤ M)
    (hd : 0 < d) :
    |miss (P (localFraction G (m + t))) (localTest P G m) -
      scoreCDF (P 0) (normScore Z G) t| ≤
        stepBand (P 0) (normScore Z G) d t + windowError K G m M / d := by
  obtain ⟨c, hc⟩ := h.approx ht
  have hm := h.width.trans h.center
  have he := hc 0 (by rw [abs_zero]; exact h.radius.le)
  rw [add_zero] at he
  refine (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hm)).mp ?_
  rw [mul_add]
  refine (coupled_test c (zero_le_one.trans hm) hd ?_).trans (add_le_add
    (le_refl _) (le_mul_of_one_le_left (div_nonneg h.error_nonneg hd.le) hm))
  refine le_trans ?_ he
  refine c.law.expect_mono fun y => le_of_eq ?_
  congr 1
  unfold scoreApprox
  ring

theorem ScoreWindow.local_upper (h : ScoreWindow P Z K G m M) (hm : m = G * w + b)
    (hb : |b| ≤ M) (hd : 0 < d) (ht : |t| ≤ M) :
    windowRisk P (localTest P G m) G w m t ≤
      scoreRisk (P 0) (normScore Z G) b t + 2 * M * stepBand (P 0) (normScore Z G) d t +
        2 * M * (windowError K G m M / d) := by
  have hh := abs_add_le t b
  have hn : |t + b| ≤ 2 * M := by linarith
  have he := mul_le_mul hn (h.local_close ht hd) (abs_nonneg _) (by linarith [h.radius])
  rw [← abs_mul] at he
  rw [windowRisk_hinge _ _ h.scale hm (h.mem ht), scoreRisk, hingeLoss, hingeLoss]
  linarith only [(abs_le.mp he).1]

end Rati.SLT.Switch
