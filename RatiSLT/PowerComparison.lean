/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExponentCeiling

/-! # Comparisons with arbitrarily small slack in the exponent

An upper bound on all powers strictly greater than one
transfers every decay exponent, even with a different
reference scale. The scale only needs to be eventually
positive.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {B R S X : ℕ → ℝ} {a b t : ℝ}

theorem PowerDecay.of_powers (h : PowerDecay B R a) (hb : ∀ᶠ n in atTop, 0 < B n)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (he : ∀ b > (1 : ℝ), (fun n => S n ^ b) =O[atTop] R) :
    PowerDecay B S a := by
  intro t ht
  have hm : ∀ᶠ b in 𝓝[>] (1 : ℝ), t * b < a := by
    have hh : Continuous fun b : ℝ => t * b := by fun_prop
    exact (hh.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa using ht :
      t * 1 < a))).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, ht', hb'⟩ := (hm.and self_mem_nhdsWithin).exists
  have hp : 0 < b := zero_lt_one.trans hb'
  have hz := ((h.of_isBigO (he b hb')) _ ht').rpow_const
    (p := b⁻¹) (.inr (by positivity))
  rw [zero_rpow (by positivity : b⁻¹ ≠ 0)] at hz
  refine hz.congr' ?_
  filter_upwards [hb, hs] with n hn hs'
  rw [rpow_mul hn.le, ← mul_rpow (rpow_pos_of_pos hn _).le hs',
    rpow_rpow_inv (mul_nonneg (rpow_pos_of_pos hn _).le hs') hp.ne']

theorem power_small (ht : Tendsto X atTop (𝓝 0)) (hx : ∀ᶠ n in atTop, 0 < X n)
    (ha : b < a) :
    (fun n => X n ^ a) =o[atTop] (fun n => X n ^ b) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [hx] with n hn h
    exact False.elim ((rpow_pos_of_pos hn b).ne' h)
  have h := ht.rpow_const (p := a - b) (.inr (sub_nonneg.mpr ha.le))
  rw [zero_rpow (sub_pos.mpr ha).ne'] at h
  refine h.congr' ?_
  filter_upwards [hx] with n hn
  exact rpow_sub hn _ _

end Rati.SLT.Switch
