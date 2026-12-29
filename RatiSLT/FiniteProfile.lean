/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalRiskUpper
import RatiSLT.LocalRiskLower

/-! # A finite interval for the normalized Bayes risk

The center is the larger of the oracle cutoff in Fisher units
and the square root of twice the log stake. Tolerance d shifts
the candidate test further to protect the endpoint.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

def scoreCenter (G w U : ℝ) := max (G * w) (√(2 * U))

def scoreGap (G w U : ℝ) := scoreCenter G w U - G * w

theorem scoreGap_eq (G w U : ℝ) :
    scoreGap G w U = max (√(2 * U) - G * w) 0 := by
  rw [scoreGap, scoreCenter, ← max_sub_sub_right, sub_self, max_comm]

theorem scoreCenter_spec (hu : 0 ≤ U) (he : m = scoreCenter G w U) :
    G * w ≤ m ∧ U ≤ m ^ 2 / 2 ∧ (m = G * w ∨ m ^ 2 / 2 = U) := by
  have hs := sq_sqrt (mul_nonneg zero_le_two hu)
  rw [he, scoreCenter]
  rcases le_total (G * w) (√(2 * U)) with h|h
  · rw [max_eq_right h]
    exact ⟨h, by linarith, Or.inr (by linarith)⟩
  rw [max_eq_left h]
  exact ⟨le_rfl, by linarith only [hs, pow_le_pow_left₀ (sqrt_nonneg _) h 2], Or.inl rfl⟩

theorem ScoreWindow.risk_interval (h : ScoreWindow P Z K G m M)
    (hf : Optimal P f (G ^ 2) U w) (hu : 0 ≤ U) (he : m = scoreCenter G w U)
    (hb : b = m - G * w) (hd : 0 < d) (hw : b + d ≤ M)
    (hg : 6 * K * (m + d) ^ 2 ≤ G) (hi : m + d + M ≤ G / 2)
    (hs : 2 ≤ exp (m ^ 2 / 2)) (ht : 4 * M ^ 2 ≤ exp ((m - M) * d - 1)) :
    loss P f (G ^ 2) U w ∈ Icc ((1 + b ^ 2) / 2 - lowerError K G m M b d)
      ((1 + (b + d) ^ 2) / 2 + upperError K G (m + d) M d U) := by
  obtain ⟨ha, _, hx⟩ := scoreCenter_spec hu he
  have hb' : b ∈ Icc 0 M := ⟨by linarith, by linarith⟩
  have hj : ScoreWindow P Z K G (m + d) M :=
    ⟨h.score, h.continuous, h.budget, h.info, h.width, by linarith [h.center], hi⟩
  constructor
  · refine h.rule_lower (by linarith) hb' hd f (ceiling_affordable h.radius.le hb' hu ?_ hs ht)
    exact hx.imp_left (fun h' => by linarith)
  apply hj.optimal_upper hf hg (show m + d = G * w + (b + d) by linarith) _ hd
  rwa [abs_of_nonneg (add_nonneg hb'.1 hd.le)]

end Rati.SLT.Switch
