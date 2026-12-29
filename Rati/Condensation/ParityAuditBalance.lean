/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAuditRadius

/-!
# Balancing errors on agreements and disagreements

Mix both disagreement rows into the target mean with weight h each.
Three possible costs are 1-h, 2(2-b)h and b(1+2h), where b denotes
the odds of disagreement. The optimum switches at p = 1/3.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

/-- Conditions on the weight given to each disagreement row and
the resulting total error per unit of the normalized excess. -/
structure Balance (b h c : ℝ) : Prop where
  nonneg : 0 ≤ h
  half : 2 * h ≤ 1
  level : 1 - h = c
  left : 2 * (2 - b) * h ≤ c
  right : b * (1 + 2 * h) ≤ c

variable (n : Noise)

def first := 2 * (2 - ratio n) / (1 + 2 * (2 - ratio n))
def second := 3 * ratio n / (1 + 2 * ratio n)
def factor := max (first n) (second n)
def tilt := 1 - factor n
def scale := factor n / (n.p / 2)

theorem first_ge : 1 / 2 ≤ first n := by
  have h := (ratio_mem n).2
  rw [first, le_div_iff₀ (by linarith : 0 < 1 + 2 * (2 - ratio n))]
  linarith

theorem balance : Balance (ratio n) (tilt n) (factor n) := by
  have b := ratio_mem n
  have p : 0 < 1 + 2 * (2 - ratio n) := by linarith only [b.2]
  have q : 0 < 1 + 2 * ratio n := by linarith only [b.1]
  have l : first n ≤ factor n := le_max_left _ _
  have r : second n ≤ factor n := le_max_right _ _
  unfold tilt
  refine ⟨sub_nonneg.mpr (max_le ?_ ?_), ?_, by ring, ?_, ?_⟩
  · rw [first, div_le_iff₀ p]
    linarith
  · rw [second, div_le_iff₀ q]
    linarith only [b.2]
  · linarith only [l, first_ge n]
  · rw [first, div_le_iff₀ p] at l
    linarith only [l]
  · rw [second, div_le_iff₀ q] at r
    linarith only [r]

theorem scale_pos : 0 < scale n :=
  div_pos ((half_pos zero_lt_one).trans_le ((first_ge n).trans (le_max_left _ _)))
    (half_pos n.pos)

theorem switch : second n ≤ first n ↔ n.p ≤ 1 / 3 := by
  have b := ratio_mem n
  have p : 0 < 1 + 2 * (2 - ratio n) := by linarith only [b.2]
  have q : 0 < 1 + 2 * ratio n := by linarith only [b.1]
  rw [first, second, div_le_div_iff₀ q p]
  have e : (2 * ratio n - 1) * (4 - ratio n) ≤ 0 ↔ ratio n ≤ 1 / 2 := by
    rw [← zero_mul (4 - ratio n), mul_le_mul_iff_left₀
      (by linarith only [b.2] : 0 < 4 - ratio n)]
    constructor <;> intro h <;> linarith
  have a : ratio n ≤ 1 / 2 ↔ n.p ≤ 1 / 3 := by
    rw [← mul_le_mul_iff_right₀ (mass_pos n), odds]
    constructor <;> intro h <;> linarith
  rw [← a, ← e]
  constructor <;> intro h <;> linarith

theorem low (p : n.p ≤ 1 / 3) : scale n = first n / (n.p / 2) := by
  rw [scale, factor, max_eq_left ((switch n).mpr p)]

theorem high (p : 1 / 3 < n.p) : scale n = second n / (n.p / 2) := by
  rw [scale, factor, max_eq_right (le_of_not_ge fun h => p.not_ge ((switch n).mp h))]

end Rati.Condensation.NoisyParity.Words.Public.Audit
