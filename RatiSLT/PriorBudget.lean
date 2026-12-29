/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScaledStake

/-! # Freezing the prior budget at one statistical resolution

For prices below a resolution, replacing the actual stake by
the one at a resolution costs at most the log inverse price
ratio. This error bound is uniform over all prior odds.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {A B J k K L x w U c a b r s m t : ℝ}
variable {y e p V : ℝ} {R M S T : ℕ → ℝ}

theorem budget_change (hx : 0 ≤ x) (hs : 0 < s) (hs' : s ≤ 1) :
    log (1 + x / s) - log (1 + x) ∈ Icc (0 : ℝ) (1 / s) := by
  have hn : 0 < 1 + x := by positivity
  refine ⟨sub_nonneg.mpr (log_le_log hn (by
    have := (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hx hs')
    linarith)), ?_⟩
  have he : 1 + x / s ≤ (1 + x) / s := by
    rw [add_div]
    exact add_le_add ((le_div_iff₀ hs).mpr (by simpa)) le_rfl
  have hh := log_le_log (by positivity) he
  rw [log_div hn.ne' hs.ne'] at hh
  have ha := log_le_sub_one_of_pos (by positivity : 0 < 1 / s)
  rw [one_div, log_inv] at ha
  rw [one_div]
  linarith

theorem budget_scaled (hb : 0 < B) (hk : 0 < k) (hc : 0 < c) (hx : 0 ≤ x - y)
    (hh : k * B * (x - y) ^ 2 ≤ 1 / (c / √B)) :
    |c * x - c * y| ≤ √((c / √B) / k) := by
  rw [← mul_sub, abs_of_nonneg (mul_nonneg hc.le hx)]
  apply le_sqrt_of_sq_le
  rw [one_div, inv_div] at hh
  rw [le_div_iff₀ hk, le_div_iff₀ (sqrt_pos.mpr hb)]
  have he := (le_div_iff₀ hc).mp hh
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ c * √B)
  rw [mul_assoc c _ (√B), mul_self_sqrt hb.le] at h
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [h]

end Rati.SLT.Switch
