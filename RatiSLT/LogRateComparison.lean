/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogRateLimits

/-! # Changing a sequence without changing its logarithmic rate

Multipliers of rate zero include the scale itself and
the negative logarithm of an exponentially small mass.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Filter Set Asymptotics
open scoped Topology
variable {T X Y : ℕ → ℝ} {x y a b u v s k : ℝ}

theorem LogRate.of_limit (ht : Tendsto T atTop atTop) (hx : 0 < x)
    (h : Tendsto X atTop (𝓝 x)) : LogRate T X 0 :=
  ⟨h.eventually_const_lt hx, (h.log hx.ne').div_atTop ht⟩

theorem LogRate.neg_log (h : LogRate T X x) (ht : Tendsto T atTop atTop) (hx : x < 0) :
    LogRate T (fun n => -log (X n)) 0 := by
  have hh : LogRate T (fun n => -log (X n) / T n) 0 := by
    refine .of_limit ht (neg_pos.mpr hx) ?_
    simpa only [neg_div] using h.limit.neg
  have he := hh.mul (LogRate.scale ht)
  rw [zero_add] at he
  refine he.congr ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn using
    div_mul_cancel₀ _ hn.ne'

theorem LogRate.mul_fixed (h : LogRate T X x) (ht : Tendsto T atTop atTop) (ha : 0 < a) :
    LogRate T (fun n => a * X n) x := by
  simpa only [zero_add] using (LogRate.fixed ht ha).mul h

theorem LogRate.div_fixed (h : LogRate T X x) (ht : Tendsto T atTop atTop) (ha : 0 < a) :
    LogRate T (fun n => X n / a) x := by
  simpa only [sub_zero] using h.div (LogRate.fixed ht ha)

theorem LogRate.smaller (h : LogRate T X x) (g : LogRate T Y y) (ht : Tendsto T atTop atTop)
    (he : x < y) : Tendsto (fun n => X n / Y n) atTop (𝓝 0) :=
  (h.div g).vanishes ht (sub_neg.mpr he)

theorem LogRate.squeeze (h : LogRate T X x) {Z : ℕ → ℝ} (g : LogRate T Z x)
    (ht : Tendsto T atTop atTop) (he : ∀ᶠ n in atTop, Y n ∈ Icc (X n) (Z n)) :
    LogRate T Y x := by
  have hh := ht.eventually (eventually_ge_atTop 0)
  have hp : ∀ᶠ n in atTop, 0 < Y n :=
    (h.positive.and he).mono fun _ hn => hn.1.trans_le hn.2.1
  refine ⟨hp, h.limit.squeeze' g.limit ?_ ?_⟩
  · filter_upwards [h.positive, he, hh] with n hn ha hb
    exact div_le_div_of_nonneg_right (log_le_log hn ha.1) hb
  filter_upwards [hp, he, hh] with n hn ha hb
  exact div_le_div_of_nonneg_right (log_le_log hn ha.2) hb

theorem LogRate.ordered (h : LogRate T X x) (g : LogRate T Y y) (ht : Tendsto T atTop atTop)
    (he : ∀ᶠ n in atTop, X n ≤ Y n) : x ≤ y := by
  refine le_of_tendsto_of_tendsto h.limit g.limit ?_
  filter_upwards [h.positive, he, ht.eventually (eventually_ge_atTop 0)] with n hn ha hb
  exact div_le_div_of_nonneg_right (log_le_log hn ha) hb

end Rati.SLT.Switch
