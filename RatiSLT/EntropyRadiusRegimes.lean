/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReverseEntropyRange

/-! # Regimes above and below the center mass

Off the boundary the two KL directions give the same
effective displacements. A radius smaller than the center
on the exponential scale leaves the rate unchanged. A
larger radius reaches from the cutoff to the radius rate.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}
open Switch
variable {T X R : ℕ → ℝ} {u v z b : ℝ}

theorem deficit_paid (ht : Tendsto T atTop atTop)
    (h : ∀ᶠ n in atTop, -log (1 - X n) ≤ R n) (u : ℝ) :
    ProtectedRate T (fun n => deficit (X n) (R n)) u (-u) := by
  apply ProtectedRate.of_small ht
  filter_upwards [h] with n hn
  rw [deficit, max_eq_right (sub_nonpos.mpr hn)]
  exact (exp_pos _).le

theorem deficit_small (ht : Tendsto T atTop atTop) (hp : LogRate T X x) (hx : x < 0)
    (hr : LogRate T R b) (hb : b < x) (u : ℝ) :
    ProtectedRate T (fun n => deficit (X n) (R n)) u (max x (-u)) := by
  refine LogRate.protectedRate ((hp.div_fixed ht zero_lt_two).squeeze
    (hp.mul_fixed ht zero_lt_two) ht ?_) ht _
  filter_upwards [small_mass ht hp hx, hr.positive, (hr.smaller hp ht hb).eventually_lt_const
    (half_pos one_pos)] with n hn he hh
  rw [div_lt_iff₀ hn.1.1] at hh
  exact ⟨le_max_of_le_left (by linarith only [hh, (zero_cost hn.1 hn.2).1]),
    deficit_le hn.1 hn.2 he.le⟩

theorem deficit_large (ht : Tendsto T atTop atTop) (hp : LogRate T X x) (hx : x < 0)
    (hr : LogRate T R b) (hb : x < b) (u : ℝ) :
    ProtectedRate T (fun n => deficit (X n) (R n)) u (-u) := by
  refine deficit_paid ht ?_ _
  filter_upwards [small_mass ht hp hx, hr.positive, (hp.smaller hr ht hb).eventually_lt_const
    (half_pos one_pos)] with n hn he hh
  rw [div_lt_iff₀ he] at hh
  exact (zero_cost hn.1 hn.2).2.trans (by linarith only [hh])

theorem reduced_small (ht : Tendsto T atTop atTop) (hp : LogRate T X x)
    (hr : LogRate T R b) (hb : b < x) (u : ℝ) :
    ProtectedRate T (fun n => reduced (X n) (R n)) u (max x (-u)) := by
  simpa only [sub_zero] using reduced_rate ht hp ((hr.smaller hp ht hb).div_atTop ht) u

theorem reduced_large (ht : Tendsto T atTop atTop) (hp : LogRate T X x)
    (hr : LogRate T R b) (hb : x < b) (u : ℝ) :
    ProtectedRate T (fun n => reduced (X n) (R n)) u (-u) := by
  have hm := hp.mul (LogRate.scale ht)
  rw [add_zero] at hm
  have hh := hr.div hm
  have hl := hh.limit.pos_mul_atTop (sub_pos.mpr hb) ht
  refine reduced_floor ht hp ((tendsto_exp_atTop.comp hl).congr' ?_) u
  filter_upwards [hh.positive, ht.eventually (eventually_gt_atTop 0)] with n hn he
  simp only [Function.comp_apply, div_mul_cancel₀ _ he.ne', exp_log hn, div_div]

end Rati.SLT.BinaryEntropy
