/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Occupation
import Mathlib.Analysis.Real.Sqrt

/-! # Discrete changes in a standardized score

At relative score increment e the new normalization is √(1+e²).
Errors that vanish after multiplication by any fixed power of the
current score can be propagated through polynomial recurrences.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
open Real

def Small (z f : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Tendsto (fun n => f n * z n ^ m) atTop (𝓝 0)

namespace Small

theorem tendsto (h : Small z f) : Tendsto f atTop (𝓝 0) := by
  simpa only [pow_zero, mul_one] using h 0

theorem add (hf : Small z f) (hg : Small z g) : Small z (fun n => f n + g n) := by
  intro m
  simpa only [add_mul, add_zero] using (hf m).add (hg m)

theorem sub (hf : Small z f) (hg : Small z g) : Small z (fun n => f n - g n) := by
  intro m
  simpa only [sub_mul, sub_zero] using (hf m).sub (hg m)

theorem mul (hf : Small z f) (hg : Tendsto g atTop (𝓝 a)) :
    Small z (fun n => f n * g n) := by
  intro m
  have hh := (hf m).mul hg
  rw [zero_mul] at hh
  exact hh.congr fun _ => mul_right_comm _ _ _

theorem const_mul (hf : Small z f) (c : ℝ) : Small z (fun n => c * f n) := by
  intro m
  simpa only [mul_assoc, mul_zero] using (hf m).const_mul c

theorem div (hf : Small z f) (hg : Tendsto g atTop (𝓝 a)) (ha : a ≠ 0) :
    Small z (fun n => f n / g n) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv₀ ha)

theorem pow_mul (hf : Small z f) (k : ℕ) : Small z (fun n => z n ^ k * f n) := by
  intro m
  exact (hf (k + m)).congr fun _ => by rw [pow_add]; ring

theorem score (hf : Small z f) : Small z (fun n => z n * f n) := by
  simpa only [pow_one] using hf.pow_mul 1

theorem next (hf : Small z f) (hz : Small z (fun n => z (n + 1) - z n)) :
    Small z (fun n => z (n + 1) * f n) := by
  convert hf.score.add (hf.mul hz.tendsto) using 1
  ext n
  ring

theorem bound (hf : Small z f) (hg : ∀ i, |g i| ≤ |f i|) : Small z g := by
  intro m
  refine squeeze_zero_norm (fun i => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (hf m))
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)

end Small

def factor (e : ℕ → ℝ) (i : ℕ) := √(1 + e i ^ 2)
def drift (z e : ℕ → ℝ) (i : ℕ) := -z (i + 1) / (factor e i + 1)

structure ScoreStep (z e : ℕ → ℝ) : Prop where
  step : ∀ i, z (i + 1) * factor e i = z i + e i
  light : Small z e

namespace ScoreStep

variable (h : ScoreStep z e)
include h

theorem factor_top : Tendsto (factor e) atTop (𝓝 1) := by
  have hh := ((h.light.tendsto.pow 2).const_add 1).sqrt
  norm_num at hh
  exact hh

theorem factor_small : Small z (fun i => factor e i - 1) := by
  have he := (h.light.mul h.light.tendsto).div (h.factor_top.add_const 1) (by norm_num)
  convert he using 1
  ext i
  rw [eq_div_iff (by unfold factor; positivity)]
  have hh : factor e i ^ 2 = 1 + e i ^ 2 := Real.sq_sqrt (by positivity)
  linarith only [hh]

theorem difference : Small z (fun i => z (i + 1) - z i) := by
  have he := (h.light.sub h.factor_small.score).div h.factor_top one_ne_zero
  convert he using 1
  ext i
  rw [eq_div_iff (by unfold factor; positivity)]
  linarith only [h.step i]

theorem drift_error : Small z (fun i => drift z e i + z i / 2) := by
  have he := ((h.factor_small.score.sub (h.difference.const_mul 2)).div
    ((h.factor_top.add_const 1).const_mul 2) (by norm_num))
  convert he using 1
  ext i
  rw [drift]
  have hp : 0 < factor e i + 1 := by unfold factor; positivity
  field_simp
  ring

theorem linear_error : Small z (fun i => e i * drift z e i) := by
  have he := (h.light.next h.difference).div (h.factor_top.add_const 1) (by norm_num)
  convert he.const_mul (-1) using 1
  ext i
  rw [drift]
  ring

theorem expand (i : ℕ) : z (i + 1) - z i = e i + e i ^ 2 * drift z e i := by
  have he : e i ^ 2 = (factor e i - 1) * (factor e i + 1) := by
    have hh : factor e i ^ 2 = 1 + e i ^ 2 := Real.sq_sqrt (by positivity)
    linarith only [hh]
  rw [drift, he, mul_assoc, mul_div_cancel₀ _ (by unfold factor; positivity)]
  linarith only [h.step i]

end ScoreStep
end Rati.Learning.Occupation
