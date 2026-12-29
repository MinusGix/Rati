/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ActionShift

/-! # Endpoint transfer over the entire interval from zero to twice the center

Below the score threshold the log likelihood has slack
proportional to m d. This cancels the length of the interval
when we integrate the mean absolute error.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

def frequencyCeiling (m d : ℝ) := m ^ 2 / 2 - m * d / 4

theorem frequency_step (hm : 0 < m) (hd : d ∈ Ioc 0 m) (ht : |t| ≤ m) (x y : ℝ) :
    scoreStep (y - frequencyCeiling m d) 0 ≤
      scoreStep x (t + d) + |y - scoreApprox (m + t) (m + t) x| * (4 / (m * d)) := by
  have hp := hd.1
  have hn : 0 ≤ |y - scoreApprox (m + t) (m + t) x| * (4 / (m * d)) := by positivity
  by_cases ha : 0 < x + (t + d)
  · rw [show scoreStep x (t + d) = 1 from ite_eq_left ha]
    exact (scoreStep_mem _ _).2.trans (le_add_of_nonneg_right hn)
  have he : scoreApprox (m + t) (m + t) x ≤ frequencyCeiling m d - m * d / 4 := by
    unfold scoreApprox frequencyCeiling
    have hx := mul_le_mul_of_nonneg_left (show x + t ≤ -d by linarith)
      (show 0 ≤ m + t by linarith [(abs_le.mp ht).1])
    linarith only [hx, mul_le_mul_of_nonneg_right hd.2 hp.le, sq_nonneg (t + d)]
  unfold scoreStep
  rw [ite_eq_right ha, zero_add]
  split
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [le_abs_self (y - scoreApprox (m + t) (m + t) x)]
  exact hn

theorem ScoreWindow.frequency_transfer (h : ScoreWindow P Z K G m m) (ht : |t| ≤ m)
    (hd : d ∈ Ioc 0 m) (f : A → Bool) :
    miss (P (localFraction G (m + t))) f ≤ scoreCDF (P 0) (normScore Z G) (t + d) +
      (exp (frequencyCeiling m d) * miss (P 0) f + windowError K G m m * (4 / (m * d))) := by
  obtain ⟨c, hc⟩ := h.approx ht
  have he := c.law.expect_mono fun y =>
    frequency_step h.radius hd ht (normScore Z G y.1) (localEvidence P G (m + t) y.2)
  rw [ProbDist.expect_add, ProbDist.expect_mul_const,
    c.left (fun y => scoreStep (normScore Z G y) (t + d)),
    c.right (fun y => scoreStep (localEvidence P G (m + t) y - frequencyCeiling m d) 0)] at he
  have hx := miss_truncated (h.score.positive 0)
    (h.score.positive (localFraction G (m + t))) f (frequencyCeiling m d)
  have hh := mul_le_mul_of_nonneg_right (hc t ht)
    (by have := h.radius; have := hd.1; positivity : 0 ≤ 4 / (m * d))
  unfold scoreCDF
  unfold localEvidence logEvidence at he hh
  linarith only [he, hx, hh]

end Rati.SLT.Switch
