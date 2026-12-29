/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherRadius

/-! # From additive root errors to exact normalized limits

The limiting margin can be zero or negative. A positive
diverging margin also gives an asymptotic equivalent with
no convergence assumption on the normalizing factor.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {A B J k K L x w U c a b r s m t : ℝ}
variable {R M S T : ℕ → ℝ} {d : ℝ}

theorem root_margin_limit (ht : Tendsto T atTop atTop)
    (hm : Tendsto (fun n => M n / T n) atTop (𝓝 d))
    (hh : ∀ᶠ n in atTop, |R n - max (M n) 0| ≤ a) :
    Tendsto (fun n => R n / T n) atTop (𝓝 (max d 0)) := by
  have ht' := ht.eventually (eventually_gt_atTop 0)
  have hz : Tendsto (fun n => (R n - max (M n) 0) / T n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := a)).div_atTop ht)
    filter_upwards [hh, ht'] with n h ht₀
    rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos ht₀]
    exact div_le_div_of_nonneg_right h ht₀.le
  have h := hz.add (hm.max (tendsto_const_nhds (x := (0 : ℝ))))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [ht'] with n hn
  rw [sub_div, div_eq_mul_inv (max _ _), max_mul_of_nonneg _ _ (by positivity),
    zero_mul, ← div_eq_mul_inv, sub_add_cancel]

theorem root_loss_limit (ht : Tendsto T atTop atTop)
    (hm : Tendsto (fun n => M n / T n) atTop (𝓝 d))
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hs : ∀ᶠ n in atTop, 0 < S n)
    (hh : ∀ᶠ n in atTop, |√(R n / S n) - max (M n) 0| ≤ a) :
    Tendsto (fun n => R n / (S n * T n ^ 2)) atTop (𝓝 (max d 0 ^ 2)) := by
  have h := root_margin_limit (R := fun n => √(R n / S n)) ht hm hh
  refine (h.pow 2).congr' ?_
  filter_upwards [hr, hs] with n hr' hs'
  rw [div_pow, sq_sqrt (div_nonneg hr' hs'.le)]
  ring

theorem root_loss_equivalent (hm : Tendsto M atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hs : ∀ᶠ n in atTop, 0 < S n)
    (hh : ∀ᶠ n in atTop, |√(R n / S n) - max (M n) 0| ≤ a) :
    R ~[atTop] fun n => S n * M n ^ 2 := by
  have ht := hm.eventually (eventually_gt_atTop 0)
  have h : Tendsto (fun n => M n / M n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (ht.mono fun _ hn => (div_self hn.ne').symm)
  have he := root_loss_limit hm h hr hs hh
  rw [max_eq_left zero_le_one, one_pow] at he
  apply (isEquivalent_iff_tendsto_one _).mpr he
  exact (ht.and hs).mono fun _ h' => (mul_pos h'.2 (sq_pos_of_pos h'.1)).ne'

end Rati.SLT.Switch
