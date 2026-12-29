/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RootLossLimit

/-! # A square-root estimate for a displaced threshold

A bound with a geometric mean error becomes additive on the
square-root scale. This also controls divergent worst losses
when the cost of one resolution tends to zero.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {A B J k K L x w U c a b r s m t : ℝ}
variable {y e p V : ℝ} {R M S T : ℕ → ℝ}

theorem root_displacement (hx : 0 ≤ x) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hh : |x - a| ≤ e + √(4 * (a * e))) :
    |√x - √a| ≤ 3 * √e := by
  have ht' : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), ht', sqrt_mul ha] at hh
  have ht := abs_le.mp hh
  have hu : √x ≤ √a + √e :=
    sqrt_le_iff.mpr ⟨by positivity, by
      linarith only [ht.2, sq_sqrt ha, sq_sqrt he]⟩
  rw [abs_le]
  refine ⟨?_, by linarith only [hu, sqrt_nonneg e]⟩
  rcases le_or_gt (√a) (√e) with hl|hl
  · linarith only [hl, sqrt_nonneg x, sqrt_nonneg e]
  have h : e ≤ √a * √e :=
    (mul_self_sqrt he).symm.trans_le (mul_le_mul_of_nonneg_right hl.le (sqrt_nonneg _))
  rcases le_total (√a) (√x) with h₁|h₁
  · linarith only [h₁, sqrt_nonneg e]
  apply (mul_le_mul_iff_right₀ ((sqrt_nonneg e).trans_lt hl)).mp
  linarith only [h, ht.1, sq_sqrt hx, sq_sqrt ha,
    mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr h₁)]

theorem root_change (hx : 0 ≤ x) (ha : 0 ≤ a) :
    |√x - √a| ≤ √|x - a| := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  rcases le_total x a with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [sq_sqrt hx, sq_sqrt ha,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (sqrt_nonneg x)]
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [sq_sqrt hx, sq_sqrt ha,
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (sqrt_nonneg a)]

theorem root_close (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hm : ∀ᶠ n in atTop, 0 ≤ M n)
    (hh : Tendsto (fun n => R n - M n) atTop (𝓝 0)) :
    Tendsto (fun n => √(R n) - √(M n)) atTop (𝓝 0) := by
  have h := hh.abs.sqrt
  rw [abs_zero, sqrt_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hr, hm] with n hn h'
  rw [sub_zero, Real.norm_eq_abs]
  exact root_change hn h'

end Rati.SLT.Switch
