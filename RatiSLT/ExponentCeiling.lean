/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RegretExponent

/-! # A ceiling from the unavoidable continuous risk

The inverse square root of exposure divided by a square
root logarithm excludes any exponent strictly above one half.
This argument is independent of the endpoint constraint.
-/

noncomputable section
namespace Rati.SLT.Switch
open Set Filter Real Asymptotics
open scoped Topology

variable {B R S : ℕ → ℝ} {a : ℝ}

theorem PowerDecay.of_isBigO (h : PowerDecay B R a) (hs : S =O[atTop] R) :
    PowerDecay B S a := by
  intro t ht
  have hh := (isBigO_refl (fun n => B n ^ t) atTop).mul hs
  exact hh.trans_tendsto (h t ht)

theorem PowerDecay.window_cap (hb : Tendsto B atTop atTop)
    (h : PowerDecay B (fun n => windowRate (B n)) a) : a ≤ 1 / 2 := by
  by_contra! hh
  obtain ⟨t, ht, ht'⟩ := exists_between hh
  have he := (isLittleO_log_rpow_rpow_atTop (1 / 2)
    (sub_pos.mpr ht)).tendsto_div_nhds_zero.comp hb
  have ha := (h t ht').mul he
  rw [mul_zero] at ha
  have hg : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    refine ha.congr' ?_
    filter_upwards [hb.eventually (eventually_gt_atTop 1)] with n hn
    have hn' := zero_lt_one.trans hn
    have hl := log_pos hn
    simp only [Function.comp_apply, windowRate_eq, rpow_sub hn', ← sqrt_eq_rpow]
    field_simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hg)

theorem PowerDecay.window_le (hb : Tendsto B atTop atTop)
    (h : PowerDecay B R a) (hl : (fun n => windowRate (B n)) =O[atTop] R) : a ≤ 1 / 2 :=
  window_cap hb (h.of_isBigO hl)

theorem PowerDecay.log_root (hb : Tendsto B atTop atTop) :
    PowerDecay B (fun n => log (B n) / √(B n)) (1 / 2) := by
  simpa only [sqrt_eq_rpow] using log_factor hb (1 / 2)

end Rati.SLT.Switch
