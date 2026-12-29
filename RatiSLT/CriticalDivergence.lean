/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RegretExponent
import RatiSLT.TransitionWidth

/-! # The KL cost of a fraction on the critical scale

A cubic approximation at zero yields an explicit error for
divergence divided by log exposure. The factor involving the
square of the critical coordinate stays bounded locally.
-/

noncomputable section
namespace Rati.SLT.Switch
open Set Filter Real Asymptotics
open scoped Topology

variable {X : ℕ → ℝ} {r A J D : ℝ}

theorem critical_divergence_error {B x : ℝ}
    (hb : 1 < B) (hj : 4 * B ≤ J) (ha : 0 < A) (hx : 0 ≤ x)
    (h : |D - x ^ 2 / 2 * J| ≤ A * B * x ^ 3) :
    |D / log B - (x * centerPrice B J) ^ 2 / 2| ≤ A * (x * centerPrice B J) ^ 2 * x := by
  have ht := zero_lt_one.trans hb
  have he : B ≤ J := by linarith
  have hl := log_pos hb
  have hu : (x * centerPrice B J) ^ 2 = x ^ 2 * J / log B := by
    rw [centerPrice, mul_pow, div_pow, sq_sqrt (ht.le.trans he), sq_sqrt hl.le, mul_div_assoc]
  rw [hu, show x ^ 2 * J / log B / 2 = x ^ 2 / 2 * J / log B by ring, ← sub_div, abs_div,
    abs_of_pos hl, div_le_iff₀ hl]
  refine h.trans ?_
  have hh := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ A * x ^ 3)
  exact (le_trans (le_of_eq (show A * B * x ^ 3 = B * (A * x ^ 3) by ring)) hh).trans_eq
    (by field_simp)

theorem critical_divergence_limit {Y Z : ℕ → ℝ}
    (hx : Tendsto X atTop (𝓝 0)) (hy : Tendsto Y atTop (𝓝 r))
    (he : ∀ᶠ n in atTop, |Z n - Y n ^ 2 / 2| ≤ A * Y n ^ 2 * X n) :
    Tendsto Z atTop (𝓝 (r ^ 2 / 2)) := by
  have hh := ((hy.pow 2).const_mul A).mul hx
  rw [mul_zero] at hh
  have h : Tendsto (fun n => Z n - Y n ^ 2 / 2) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    simpa only [sub_zero, Real.norm_eq_abs] using he
  simpa only [sub_add_cancel, zero_add] using h.add ((hy.pow 2).div_const 2)

end Rati.SLT.Switch
