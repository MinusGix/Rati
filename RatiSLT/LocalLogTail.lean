/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreNeighborhood

/-! # Centering the observable log likelihood away from the switch

At distance at least one from the center, the bias takes up
at most half the signal. The fourth central moment is uniform
over all sampling fractions.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

theorem ScoreWindow.center_mem (h : ScoreWindow P Z K G m M) :
    m ∈ Icc 0 G := by
  simpa only [add_zero] using h.mem (t := 0) (by rw [abs_zero]; exact h.radius.le)

theorem ScoreWindow.center_half (h : ScoreWindow P Z K G m M) :
    (localFraction G m).val ≤ 1 / 2 := by
  simpa only [add_zero] using h.half (t := 0) (by rw [abs_zero]; exact h.radius.le)

theorem ScoreWindow.mean_log (h : ScoreWindow P Z K G m M) (hg : 6 * K * m ^ 2 ≤ G)
    (ht : m + t ∈ Icc 0 G) (ha : 1 ≤ |t|) :
    |(P (localFraction G (m + t))).expect (localEvidence P G m) - (m ^ 2 / 2 + m * t)| ≤
      m * |t| / 2 := by
  have hn := h.scale
  have hp := h.radius.trans_le h.center
  have hk := h.budget
  have hc : 2 * m + t ≤ 3 * m * |t| := by
    linarith only [le_mul_of_one_le_right hp.le ha, le_abs_self t,
      le_mul_of_one_le_left (abs_nonneg t) (h.width.trans h.center)]
  have he := h.score.bias (localFraction G (m + t)) _ h.center_half
  rw [localFraction_val hn ht, localFraction_val hn h.center_mem,
    show G ^ 2 * (m / G) * ((m + t) / G - m / G / 2) = m ^ 2 / 2 + m * t by
      field_simp; ring] at he
  refine he.trans ?_
  rw [show K * G ^ 2 * (m / G) ^ 2 * ((m + t) / G + m / G) =
    K * m ^ 2 * (2 * m + t) / G by field_simp; ring, div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg hk (sq_nonneg m)),
    mul_le_mul_of_nonneg_right hg (mul_nonneg hp.le (abs_nonneg t))]

theorem ScoreWindow.fourth_log (h : ScoreWindow P Z K G m M) (v : unitInterval) :
    (P v).centralMoment (localEvidence P G m) 4 ≤ (K + 3 * K ^ 2) * m ^ 4 := by
  have hn := h.scale
  have he := h.score.log_fourth v h.center_half
  rw [localFraction_val hn h.center_mem] at he
  refine he.trans ((mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.info (show 2 ≤ 4 by decide))
      h.budget) _) (by positivity : 0 ≤ (m / G) ^ 4)).trans_eq ?_)
  field_simp

end Rati.SLT.Switch
