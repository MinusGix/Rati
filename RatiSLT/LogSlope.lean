/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OffsetDecay

/-! # Extracting a log rate from strict exponential tests

The lower tests give eventual positivity. The assumptions
make no assertion about the exponential at the boundary.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {B X Y Z : ℕ → ℝ} {r s v u a b k : ℝ}

theorem exp_weight_zero (hb : Tendsto B atTop atTop) (hs : 0 < s) :
    Tendsto (fun n => exp (-s * √(log (B n)))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((window_root_log.comp hb).const_mul_atTop hs))

theorem exp_weight_top (hb : Tendsto B atTop atTop) (hs : s < 0) :
    Tendsto (fun n => exp (-s * √(log (B n)))) atTop atTop :=
  tendsto_exp_atTop.comp ((window_root_log.comp hb).const_mul_atTop (neg_pos.mpr hs))

theorem exp_upper_budget (hb : Tendsto B atTop atTop) (hs : 0 < s)
    (hx : ∀ᶠ n in atTop, 0 ≤ X n) (hk : LossBudget X k) :
    Tendsto (fun n => exp (-s * √(log (B n))) * X n) atTop (𝓝 0) := by
  have ht := (exp_weight_zero hb hs).mul_const (k + 1)
  rw [zero_mul] at ht
  exact squeeze_zero' (hx.mono fun _ hn => mul_nonneg (exp_pos _).le hn)
    ((hk _ (lt_add_one k)).mono fun _ hn => mul_le_mul_of_nonneg_left hn (exp_pos _).le) ht

theorem offset_log_slope (hb : Tendsto B atTop atTop)
    (hl : ∀ s < a, Tendsto (fun n => exp (-s * √(log (B n))) * X n) atTop atTop)
    (hu : ∀ s > a, Tendsto (fun n => exp (-s * √(log (B n))) * X n) atTop (𝓝 0)) :
    Tendsto (fun n => log (X n) / √(log (B n))) atTop (𝓝 a) := by
  have hp : ∀ᶠ n in atTop, 0 < X n := by
    filter_upwards [(hl (a - 1) (sub_lt_self _ zero_lt_one)).eventually
      (eventually_gt_atTop 0)] with n hn using pos_of_mul_pos_right hn (exp_pos _).le
  refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩
  · filter_upwards [(hl s hs).eventually (eventually_gt_atTop 1), hp,
      hb.eventually (eventually_gt_atTop 1)] with n hn hx hg
    rw [neg_mul, exp_neg, lt_inv_mul_iff₀ (exp_pos _), mul_one] at hn
    rw [lt_div_iff₀ (sqrt_pos.mpr (log_pos hg))]
    exact (lt_log_iff_exp_lt hx).mpr hn
  filter_upwards [(hu s hs).eventually_lt_const zero_lt_one, hp,
    hb.eventually (eventually_gt_atTop 1)] with n hn hx hg
  rw [neg_mul, exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_one] at hn
  rw [div_lt_iff₀ (sqrt_pos.mpr (log_pos hg))]
  exact (log_lt_iff_lt_exp hx).mpr hn

end Rati.SLT.Switch
