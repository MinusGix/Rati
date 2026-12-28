/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LogBoundary

/-! # Removing a logarithm from a positive decreasing series

Cauchy condensation gives invariance under fixed changes in the
mesh and replaces f(log n)/n by f(n). All assumptions are on tails.
-/

noncomputable section
namespace Rati.Learning.LogEpoch
open Set Filter
open scoped Topology

variable {j i : ℕ} {a z t : ℝ} {S T : ℕ → ℝ}
variable {B D : ℝ → ℝ} {A F : ℕ → ℝ} {c : ℝ}
open Real
variable {f g : ℝ → ℝ} {x y b : ℝ}

structure DecreasingTail (f : ℝ → ℝ) : Prop where
  nonneg : ∀ᶠ x in atTop, 0 ≤ f x
  decreases : ∀ᶠ x in atTop, ∀ y ≥ x, f y ≤ f x

namespace DecreasingTail

theorem condensed (h : DecreasingTail f) (ha : 0 < a) :
    (Summable fun j => width j * f (a * width j)) ↔
      Summable (fun j : ℕ => f (a * j)) := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hm : ∀ᶠ j : ℕ in atTop, f (a * ((j + 1 : ℕ) : ℝ)) ≤ f (a * j) := by
    filter_upwards [ht.eventually h.decreases] with j hj
    exact hj _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) ha.le)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, width] using
    (summable_condensed_iff_of_eventually_nonneg (f := fun j => f (a * j))
      (ht.eventually h.nonneg) hm)

theorem rescale (h : DecreasingTail f) (ha : 0 < a) (hb : 0 < b)
    (hs : Summable fun j : ℕ => f (a * j)) : Summable (fun j : ℕ => f (b * j)) := by
  obtain ⟨k, hk⟩ := ((width_top.const_mul_atTop hb).eventually (eventually_ge_atTop a)).exists
  rw [← h.condensed hb, ← summable_nat_add_iff k]
  apply ((h.condensed ha).mpr hs |>.mul_left (width k)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(width_top.const_mul_atTop ha).eventually h.decreases,
    (tendsto_add_atTop_nat k).eventually ((width_top.const_mul_atTop hb).eventually h.nonneg)]
    with j hj hn
  have he : width (j + k) = width k * width j := by rw [Nat.add_comm, width, pow_add]; rfl
  have hh : a * width j ≤ b * width (j + k) := by
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (width_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (width_pos _).le hn), ← mul_assoc, ← he]
  exact mul_le_mul_of_nonneg_left (hj _ hh) (width_pos _).le

theorem mesh (h : DecreasingTail f) (ha : 0 < a) :
    (Summable fun j : ℕ => f (a * j)) ↔ Summable (fun j : ℕ => f j) := by
  simpa only [one_mul] using (show (Summable fun j : ℕ => f (a * j)) ↔
    Summable (fun j : ℕ => f (1 * j)) from
      ⟨h.rescale ha zero_lt_one, h.rescale zero_lt_one ha⟩)

theorem log_div (h : DecreasingTail f) : DecreasingTail (fun x => f (log x) / x) := by
  constructor
  · filter_upwards [tendsto_log_atTop.eventually h.nonneg, eventually_gt_atTop 0] with x hx hp
    exact div_nonneg hx hp.le
  filter_upwards [tendsto_log_atTop.eventually (h.decreases.and h.nonneg),
    eventually_gt_atTop 0] with x hx hp y hy
  exact div_le_div₀ hx.2 (hx.1 _ (log_le_log hp hy)) hp hy

theorem remove_log (h : DecreasingTail f) :
    (Summable fun n : ℕ => f (log n) / (n : ℝ)) ↔ Summable (fun n : ℕ => f n) := by
  have hc := h.log_div.condensed zero_lt_one
  simp only [one_mul] at hc
  rw [← hc, ← h.mesh (log_pos one_lt_two)]
  apply summable_congr_atTop
  filter_upwards with n
  rw [mul_div_cancel₀ _ (width_pos n).ne', width, log_pow, mul_comm]

end DecreasingTail

/-- The score crossing rate on the log clock. -/
def density (B : ℝ → ℝ) (x : ℝ) :=
  Real.sqrt (B (exp x)) * exp (-(B (exp x) / 2))

theorem density_antitone (hx : 1 ≤ x) (hxy : x ≤ y) :
    √y * exp (-(y / 2)) ≤ √x * exp (-(x / 2)) := by
  have hp := zero_le_one.trans hx
  have h₁ := Real.one_le_sqrt.mpr hx
  have h₂ := Real.sqrt_le_sqrt hxy
  have he : √y - √x ≤ (y - x) / 2 := by
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ √y + √x by linarith only [h₁, h₂])
      (sub_nonneg.mpr h₂)
    linarith only [hh, Real.sq_sqrt hp, Real.sq_sqrt (hp.trans hxy)]
  have hu : √y ≤ √x * exp ((y - x) / 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.sqrt_nonneg _))
    linarith only [he, mul_le_mul_of_nonneg_right h₁
      (div_nonneg (sub_nonneg.mpr hxy) zero_le_two)]
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem Boundary.decreasing (h : Boundary B) : DecreasingTail (density B) := by
  obtain ⟨b, hb⟩ := h.mono
  refine ⟨Eventually.of_forall fun _ => mul_nonneg (sqrt_nonneg _) (exp_pos _).le, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop b),
    (h.grow.comp tendsto_exp_atTop).eventually (eventually_ge_atTop 1)] with x hx hp y hy
  have he := exp_le_exp.mpr hy
  exact density_antitone hp (hb hx (hx.trans he) he)

/-- The choice of the number 10 and the dyadic mesh disappears
in the equivalent ordinary series over log time. -/
theorem Boundary.series (h : Boundary B) :
    UpperClass B ↔ Summable (fun n : ℕ => density B n) := by
  have ht := h.decreasing
  have hp : (0 : ℝ) < 10 := by norm_num
  rw [← ht.mesh hp, ← ht.condensed hp]
  apply summable_congr_atTop
  filter_upwards [(h.grow.comp start_top).eventually (eventually_ge_atTop 0)] with j hj
  rw [term_eq (show 0 ≤ B (start j) from hj), mul_assoc]
  rfl

end Rati.Learning.LogEpoch
