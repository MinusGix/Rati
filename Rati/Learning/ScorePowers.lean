/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScoreStep
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The Gaussian moment recurrence from a finite step

A power of the standardized score has a linear fluctuation and
a drift proportional to the log-clock increment. The remainder
after dividing by that increment tends to zero, including on
paths with infinitely many pauses.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
open Real

/-- Generator of a standard Ornstein-Uhlenbeck process on the
monomial of degree k+1. -/
def generator (k : ℕ) (x : ℝ) :=
  ((k : ℝ) + 1) / 2 * (k * x ^ (k - 1) - x ^ (k + 1))

theorem generator_succ (k : ℕ) (x : ℝ) :
    generator (k + 1) x =
      x * generator k x + (k + 1 : ℝ) * x ^ k - x ^ (k + 1) * (x / 2) := by
  cases k with
  | zero => norm_num [generator]; ring
  | succ k =>
    simp only [generator, Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
    ring

theorem Small.generator_mul (hf : Small z f) (k : ℕ) :
    Small z (fun i => generator k (z i) * f i) := by
  have he := (((hf.pow_mul (k - 1)).const_mul k).sub (hf.pow_mul (k + 1))).const_mul
    (((k : ℝ) + 1) / 2)
  convert he using 1
  ext i
  unfold generator
  ring

def tick (e : ℕ → ℝ) (i : ℕ) := log (1 + e i ^ 2)

theorem tick_bounds (e : ℕ → ℝ) (i : ℕ) :
    e i ^ 2 / (1 + e i ^ 2) ≤ tick e i ∧ tick e i ≤ e i ^ 2 := by
  have hp : 0 < 1 + e i ^ 2 := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  refine ⟨?_, by unfold tick; linarith only [Real.log_le_sub_one_of_pos hp]⟩
  have he : e i ^ 2 / (1 + e i ^ 2) = 1 - (1 + e i ^ 2)⁻¹ := by field_simp; ring
  rw [he, tick]
  linarith only [hl]

theorem tick_nonneg (e : ℕ → ℝ) (i : ℕ) : 0 ≤ tick e i :=
  log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

def excess (e : ℕ → ℝ) (i : ℕ) :=
  (e i ^ 2 - tick e i) / tick e i

theorem excess_bound (e : ℕ → ℝ) (i : ℕ) : |excess e i| ≤ |e i * e i| := by
  obtain ⟨hl, hu⟩ := tick_bounds e i
  rcases (tick_nonneg e i).eq_or_lt with h | h
  · rw [excess, ← h, div_zero, abs_zero]
    exact abs_nonneg _
  rw [excess, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) h.le),
    ← sq, abs_of_nonneg (sq_nonneg _), div_le_iff₀ h]
  rw [div_le_iff₀ (by positivity)] at hl
  linarith only [hl]

theorem tick_mul (e : ℕ → ℝ) (i : ℕ) :
    tick e i * (1 + excess e i) = e i ^ 2 := by
  by_cases he : e i = 0
  · simp [tick, he]
  have hp : 0 < tick e i := Real.log_pos (lt_add_of_pos_right _ (sq_pos_of_ne_zero he))
  rw [excess, mul_add, mul_div_cancel₀ _ hp.ne', mul_one, add_sub_cancel]

namespace ScoreStep

variable (h : ScoreStep z e)
include h

theorem power (k : ℕ) :
    ∃ f, Small z f ∧ ∀ i, z (i + 1) ^ (k + 1) - z i ^ (k + 1) =
      ((k : ℝ) + 1) * z i ^ k * e i + e i ^ 2 * (generator k (z i) + f i) := by
  induction k with
  | zero =>
    refine ⟨_, h.drift_error, fun i => ?_⟩
    simp only [generator, Nat.cast_zero, zero_add, zero_mul, zero_sub, pow_zero, pow_one,
      one_mul]
    linarith only [h.expand i]
  | succ k ih =>
    obtain ⟨f, hf, he⟩ := ih
    have hh := (((hf.next h.difference).add (h.difference.generator_mul k)).add
      ((h.linear_error.pow_mul k).const_mul ((k : ℝ) + 1))).add
        (h.drift_error.pow_mul (k + 1))
    refine ⟨_, hh, fun i => ?_⟩
    rw [generator_succ, Nat.cast_succ, pow_succ (z (i + 1)) (k + 1),
      pow_succ (z i) (k + 1)]
    linear_combination z (i + 1) * he i +
      (z i ^ (k + 1) + ((k : ℝ) + 1) * z i ^ k * e i) * h.expand i

theorem log_power (k : ℕ) :
    ∃ f, Tendsto f atTop (𝓝 0) ∧ ∀ i, z (i + 1) ^ (k + 1) - z i ^ (k + 1) =
      ((k : ℝ) + 1) * z i ^ k * e i + tick e i * (generator k (z i) + f i) := by
  obtain ⟨g, hg, he⟩ := h.power k
  have ha := (h.light.mul h.light.tendsto).bound (excess_bound e)
  have hh := (hg.add (ha.generator_mul k)).add (hg.mul ha.tendsto)
  refine ⟨_, hh.tendsto, fun i => ?_⟩
  rw [he, ← tick_mul e i]
  ring

end ScoreStep
end Rati.Learning.Occupation
