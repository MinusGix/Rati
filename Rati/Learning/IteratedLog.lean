/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TimeUniform

/-! # Upper and lower laws of the iterated logarithm

The clock may be random or grow arbitrarily slowly. These properties
describe individual paths, with the leading factor √2 kept explicit.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {S T : ℕ → ℝ} {c t : ℝ}

def lilScale (t : ℝ) := Real.sqrt (t * Real.log (Real.log t))

theorem lilScale_nonneg (t : ℝ) : 0 ≤ lilScale t := Real.sqrt_nonneg _

theorem lilScale_top : Tendsto lilScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (tendsto_id.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

def LILUpper (S T : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 2 < c → ∀ᶠ n in atTop, S n ^ 2 ≤ c * T n * Real.log (Real.log (T n))

def LILPositive (S T : ℕ → ℝ) : Prop :=
  ∀ c ∈ Ioo (0 : ℝ) (Real.sqrt 2), ∃ᶠ n in atTop, c * lilScale (T n) < S n

structure HasLIL (S T : ℕ → ℝ) : Prop where
  grow : Tendsto T atTop atTop
  upper : LILUpper S T
  pos : LILPositive S T
  neg : LILPositive (fun n => -S n) T

theorem LILUpper.eventual (h : LILUpper S T) (hc : Real.sqrt 2 < c) :
    ∀ᶠ n in atTop, |S n| ≤ c * lilScale (T n) := by
  have hp := (Real.sqrt_nonneg _).trans hc.le
  filter_upwards [h (c ^ 2) ((Real.sqrt_lt zero_le_two hp).mp hc)] with n hn
  rw [lilScale, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hp, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt (by rwa [← mul_assoc])

end Rati.Learning
