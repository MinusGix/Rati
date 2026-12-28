/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.Schedules

/-!
# Averaging the reward scale over speeds

At reward zero and exponent α the width is comparable to
n ^ (-max (1/2 - α) 0). Integrating the evidence and the weighted
evidence requires the first and third powers of this width.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open MeasureTheory Set Filter
open scoped Topology ENNReal

def width (n : ℕ) (α : ℝ) := (n : ℝ) ^ (-max (1 / 2 - α) 0)

def moment (μ : Measure ℝ) (k n : ℕ) := ∫ α, width n α ^ k ∂μ

def zeroRate (μ : Measure ℝ) (n : ℕ) := moment μ 3 n / moment μ 1 n

variable {n : ℕ} {α : ℝ}

theorem width_pos (hn : 1 ≤ n) (α : ℝ) : 0 < width n α :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n from hn)) _

theorem width_le_one (hn : 1 ≤ n) (α : ℝ) : width n α ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    (neg_nonpos.mpr (le_max_right _ _))

theorem width_continuous (hn : 1 ≤ n) : Continuous (width n) :=
  (Real.continuous_const_rpow (by positivity : (n : ℝ) ≠ 0)).comp
    (by fun_prop : Continuous fun α : ℝ => -max (1 / 2 - α) 0)

theorem width_strong (h : α ≤ 1 / 2) (n : ℕ) :
    width n α = (n : ℝ) ^ (α - 1 / 2) := by
  rw [width, max_eq_left (sub_nonneg.mpr h), neg_sub]

theorem width_weak (h : 1 / 2 ≤ α) (n : ℕ) : width n α = 1 := by
  rw [width, max_eq_right (sub_nonpos.mpr h), neg_zero, Real.rpow_zero]

private theorem width_square (hn : 1 ≤ n) (α : ℝ) :
    1 ≤ (2 + strength (batch (decay α) n)) * width n α ^ 2 ∧
    (2 + strength (batch (decay α) n)) * width n α ^ 2 ≤ 3 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [add_mul, strength_batch_decay _ hn]
  rcases le_total α (1 / 2) with h | h
  · have he : (n : ℝ) ^ (1 - 2 * α) * width n α ^ 2 = 1 := by
      rw [width_strong h, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      norm_num [show 1 - 2 * α + (α - 1 / 2) * 2 = 0 by ring]
    rw [he]
    have hl := pow_le_pow_left₀ (width_pos hn α).le (width_le_one hn α) 2
    constructor <;> linarith only [hl, sq_nonneg (width n α)]
  · rw [width_weak h, one_pow, mul_one, mul_one]
    have hu : (n : ℝ) ^ (1 - 2 * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    exact ⟨by linarith only [Real.rpow_nonneg hp.le (1 - 2 * α)], by linarith only [hu]⟩

theorem width_comparison (hn : 1 ≤ n) (α : ℝ) (k : ℕ) :
    let r := (Real.sqrt (2 + strength (batch (decay α) n)) ^ k)⁻¹
    (1 / 2 : ℝ) ^ k * width n α ^ k ≤ r ∧ r ≤ width n α ^ k := by
  let s := Real.sqrt (2 + strength (batch (decay α) n))
  have hp : 0 < s := by unfold s; have := strength_nonneg (batch (decay α) n); positivity
  have hw := width_pos hn α
  have h := width_square hn α
  have he : (s * width n α) ^ 2 = (2 + strength (batch (decay α) n)) * width n α ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [strength_nonneg (batch (decay α) n)])]
  have hl : 1 ≤ s * width n α := by nlinarith only [h.1, he, mul_pos hp hw]
  have hu : s * width n α ≤ 2 := by nlinarith only [h.2, he]
  dsimp only
  rw [← inv_pow, ← mul_pow]
  have ha : 1 / 2 * width n α ≤ s⁻¹ := by
    rw [← one_div, le_div_iff₀ hp]
    linarith only [hu]
  have hb : s⁻¹ ≤ width n α := (inv_le_iff_one_le_mul₀ hp).mpr (by rwa [mul_comm])
  exact ⟨pow_le_pow_left₀ (by positivity) ha k, pow_le_pow_left₀ (inv_pos.mpr hp).le hb k⟩

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem width_integrable (hn : 1 ≤ n) (k : ℕ) :
    Integrable (fun α => width n α ^ k) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    ((width_continuous hn).pow k).aestronglyMeasurable (Eventually.of_forall fun α => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (width_pos hn α).le _)]
  exact pow_le_one₀ (width_pos hn α).le (width_le_one hn α)

theorem moment_pos (hn : 1 ≤ n) (k : ℕ) : 0 < moment μ k n := by
  rw [moment, integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun α => (pow_pos (width_pos hn α) k).le) (width_integrable μ hn k)]
  have he : Function.support (fun α => width n α ^ k) = univ :=
    eq_univ_of_forall fun α => (pow_pos (width_pos hn α) k).ne'
  simp [he]

theorem zeroRate_pos (hn : 1 ≤ n) : 0 < zeroRate μ n :=
  div_pos (moment_pos μ hn _) (moment_pos μ hn _)

end Rati.SLT.DiscountProbe.UnknownSpeed
