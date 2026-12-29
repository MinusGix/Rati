/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportPrecision

/-!
# Rounding a two-action question with M equally likely outcomes

Use r outcomes for the first sign and s for agreement. On the
remaining outcomes answer no. The scaled even-to-odd ratio can be
made nearly one up to a loss controlled by the deficit of M d.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

namespace Rounding

variable {m : ℕ} {z : ℝ}

def first (m : ℕ) (z : ℝ) := min m (max 1 ⌊(m : ℝ) * z⌋₊)

def agree (m : ℕ) (z : ℝ) :=
  min (m - first m z) ⌊(first m z : ℝ) / z⌋₊

def factor (m : ℕ) (z : ℝ) := (agree m z : ℝ) * z / first m z

def scale (m : ℕ) (z : ℝ) := (first m z : ℝ) * z / (2 * m)

def base (m : ℕ) (z : ℝ) := ((first m z : ℝ) + agree m z) / (2 * m)

theorem first_pos (hm : 0 < m) (z : ℝ) : 0 < first m z :=
  lt_min hm (lt_of_lt_of_le (by decide) (le_max_left _ _))

theorem first_le (m : ℕ) (z : ℝ) : first m z ≤ m := min_le_left _ _

theorem slots (m : ℕ) (z : ℝ) : first m z + agree m z ≤ m := by
  have h : agree m z ≤ m - first m z := min_le_left _ _
  have := first_le m z
  omega

theorem scale_le (hm : 0 < m) (hz : 0 < z) : scale m z ≤ z / 2 := by
  have h : (first m z : ℝ) ≤ m := by exact_mod_cast first_le m z
  unfold scale
  field_simp
  exact h

theorem scale_ge (hm : 0 < m) (hz : 0 < z) (hz' : z ≤ 1) :
    z ^ 2 / 4 ≤ scale m z := by
  have he : (m : ℝ) * z ≤ 2 * first m z := by
    have h₁ : (1 : ℝ) ≤ first m z := by exact_mod_cast first_pos hm z
    have h₂ : (m : ℝ) * z ≤ m := mul_le_of_le_one_right (by positivity) hz'
    have h₃ : ⌊(m : ℝ) * z⌋₊ ≤ first m z :=
      le_min (Nat.floor_le_of_le (by simpa using h₂)) (le_max_right _ _)
    have h₄ : (⌊(m : ℝ) * z⌋₊ : ℝ) ≤ first m z := by exact_mod_cast h₃
    linarith only [h₁, h₄, Nat.lt_floor_add_one ((m : ℝ) * z)]
  unfold scale
  field_simp
  linarith only [he]

theorem factor_le (hm : 0 < m) (hz : 0 < z) : factor m z ≤ 1 := by
  have hr : (0 : ℝ) < first m z := by exact_mod_cast first_pos hm z
  apply (div_le_one hr).mpr
  apply (le_div_iff₀ hz).mp
  have ha : agree m z ≤ ⌊(first m z : ℝ) / z⌋₊ := min_le_right _ _
  exact (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))

theorem factor_ge (hm : 0 < m) (hz : 0 < z) :
    min 1 (m * z) - z ≤ factor m z := by
  have hr : (1 : ℝ) ≤ first m z := by exact_mod_cast first_pos hm z
  have hp : (0 : ℝ) < first m z := lt_of_lt_of_le one_pos hr
  apply (le_div_iff₀ hp).mpr
  unfold agree
  rw [Nat.cast_min, Nat.cast_sub (first_le _ _), min_mul_of_nonneg _ _ hz.le]
  apply le_min
  · have h : min 1 (m * z) * first m z ≤ (m : ℝ) * z := by
      have h₁ : (first m z : ℝ) ≤ max 1 (m * z) := by
        apply (Nat.cast_le.mpr (min_le_right _ _)).trans
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le_max le_rfl (Nat.floor_le (by positivity))
      apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ min 1 (m * z))).trans
      rcases le_total ((m : ℝ) * z) 1 with he | he
      · rw [max_eq_left he, min_eq_right he, mul_one]
      rw [max_eq_right he, min_eq_left he, one_mul]
    linarith only [h]
  have hf := (div_lt_iff₀ hz).mp (Nat.lt_floor_add_one ((first m z : ℝ) / z))
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (m * z)) hp.le
  linarith only [h₁, hf, mul_le_mul_of_nonneg_left hr hz.le]

def votes (m : ℕ) (z : ℝ) (w : Row 2) :=
  (if w 0 then first m z else 0) + (if w 0 == w 1 then agree m z else 0)

theorem votes_le (m : ℕ) (z : ℝ) (w : Row 2) : votes m z w ≤ m := by
  have := slots m z
  unfold votes
  split_ifs <;> omega

def ask (hm : 0 < m) (z : ℝ) : Question :=
  ⟨fun w => bit (votes m z w / (m : ℝ))
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast votes_le m z w)⟩⟩

theorem ask_true (hm : 0 < m) (z : ℝ) (w : Row 2) :
    ask hm z w true = votes m z w / (m : ℝ) := by
  simp [ask, bit, ProbDist.dirac_apply]

theorem grid (hm : 0 < m) (z : ℝ) : Grid m (ask hm z) := by
  intro w
  exact ⟨votes m z w, by rw [ask_true, mul_div_cancel₀ _ (by positivity)]⟩

theorem probability_eq (hm : 0 < m) (hz : 0 < z) (μ : Population) :
    (yes (ask hm z) z μ true - base m z) / scale m z =
      scaledMoment z 1 μ + factor m z * scaledMoment z 2 μ := by
  have hr := first_pos hm z
  rw [probability, linked_scaled hz.ne', linked_scaled hz.ne']
  norm_num [constant, linear, quadratic, ask_true, votes, base, scale, factor]
  field_simp
  ring

end Rounding

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
