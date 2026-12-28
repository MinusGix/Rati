/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IteratedLaw

/-! # Linearizing the boundary for a logarithmic report

The tangent to the exponential is an underestimate everywhere.
Its error tends to zero on the entire upper tail above the
leading boundary. Thus the affine report satisfies the same
hierarchy all the way down to fixed additive margins.
-/

noncomputable section
namespace Rati.Learning.LogEpoch
open Set Filter
open scoped Topology

variable {j i : ℕ} {a z t : ℝ} {S T : ℕ → ℝ}
variable {B D : ℝ → ℝ} {A F : ℕ → ℝ} {c : ℝ}
open Real
variable {f g : ℝ → ℝ} {x y b : ℝ}
variable {p : ℝ} {k : ℕ}
variable {R : ℕ → ℝ}

def tangent (b y : ℝ) := b + b * (y - log b)

theorem tangent_le (hb : 0 < b) (y : ℝ) : tangent b y ≤ exp y := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (y - log b)) hb.le
  rw [exp_sub, exp_log hb, mul_div_cancel₀ _ hb.ne'] at hh
  unfold tangent
  linarith only [hh]

theorem tangent_error (hb : 0 < b) (y : ℝ) :
    exp y - tangent b y ≤ (exp y - b) ^ 2 / exp y := by
  have he := log_le_sub_one_of_pos (div_pos hb (exp_pos y))
  rw [log_div hb.ne' (exp_pos y).ne', log_exp] at he
  have hh := (le_div_iff₀ (exp_pos y)).mp (le_sub_iff_add_le'.mp he)
  rw [tangent, le_div_iff₀ (exp_pos y)]
  linarith only [mul_le_mul_of_nonneg_left hh hb.le]

def linearReport (T R : ℕ → ℝ) (n : ℕ) := tangent (leading (T n)) (R n)

theorem leading_le (k : ℕ) : ∀ᶠ t in atTop, leading t ≤ iterated k 1 t := by
  filter_upwards [scale_boundary.grow.eventually (eventually_ge_atTop 1),
    scale_boundary.grow.eventually (valid k zero_le_one).bounds] with t ht hp
  change 2 * scale t ≤ 2 * scale t + log (scale t) + 2 * penalty k 1 (scale t)
  linarith only [log_nonneg ht, hp.1]

namespace IteratedLaw
variable (h : IteratedLaw T (fun n => exp (R n)))
include h

theorem tangent_close {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, leading (T n) ≤ exp (R n) →
      exp (R n) - linearReport T R n < δ := by
  have ht := scale_boundary.grow.comp h.grow
  have he := (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero
  simp only [Real.rpow_ofNat, Real.rpow_one] at he
  have hl := (he.comp ht).const_mul 25
  rw [mul_zero] at hl
  filter_upwards [h.upper 0 2 one_lt_two 0,
    ht.eventually (eventually_ge_atTop 1),
    hl.eventually (gt_mem_nhds hδ)] with n hn hp hh hu
  change 1 ≤ scale (T n) at hp
  have hp' := zero_lt_one.trans_le hp
  have hb : 0 < leading (T n) := mul_pos zero_lt_two hp'
  rw [iterated_zero] at hn
  have hd : exp (R n) - leading (T n) ≤ 5 * log (scale (T n)) := by
    change exp (R n) - 2 * scale (T n) ≤ _
    linarith only [hn]
  refine lt_of_le_of_lt (tangent_error hb (R n)) (lt_of_le_of_lt ?_ hh)
  change _ ≤ 25 * (log (scale (T n)) ^ 2 / scale (T n))
  rw [← mul_div_assoc]
  apply div_le_div₀ (by positivity) _ hp' (le_trans ?_ hu)
  · simpa only [mul_pow, show (5 : ℝ) ^ 2 = 25 by norm_num] using
      pow_le_pow_left₀ (sub_nonneg.mpr hu) hd 2
  change scale (T n) ≤ 2 * scale (T n)
  linarith only [hp]

theorem linearize : IteratedLaw T (linearReport T R) := by
  refine ⟨h.grow, fun k p hp c => ?_, fun k c => ?_⟩
  · filter_upwards [h.upper k p hp c, (leading_boundary.grow.comp h.grow).eventually
      (eventually_gt_atTop 0)] with n hn hb
    exact (tangent_le hb (R n)).trans_lt hn
  have ht := (h.tangent_close zero_lt_one).and (h.grow.eventually (leading_le k))
  refine ((h.critical k (|c| + 1)).and_eventually ht).mono fun n hn => ?_
  obtain ⟨he, h₁, h₂⟩ := hn
  have hd := h₁ (h₂.trans (le_trans (le_add_of_nonneg_right (by positivity)) he.le))
  linarith only [hd, he, le_abs_self c]

end IteratedLaw
end Rati.Learning.LogEpoch
