/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiniteProfile

/-! # The range in which the likelihood remainder vanishes

The center tends to infinity in Fisher units and its cube
is small compared with the square root of information.
The class is stable under bounded displacements.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {G m w U b : ℕ → ℝ} {K M d r s L : ℝ}

structure CubicRange (G m : ℕ → ℝ) : Prop where
  info : Tendsto G atTop atTop
  grow : Tendsto m atTop atTop
  cube : Tendsto (fun n => m n ^ 3 / G n) atTop (𝓝 0)

theorem CubicRange.compare {x : ℕ → ℝ} (h : CubicRange G m) (hx : Tendsto x atTop atTop)
    (he : ∀ᶠ n in atTop, x n ≤ K * m n) : CubicRange G x := by
  refine ⟨h.info, hx, squeeze_zero' (g := fun n => K ^ 3 * (m n ^ 3 / G n)) ?_ ?_ ?_⟩
  · filter_upwards [h.info.eventually (eventually_ge_atTop 0),
      hx.eventually (eventually_ge_atTop 0)] with n hg hn using by positivity
  · show ∀ᶠ n in atTop, x n ^ 3 / G n ≤ K ^ 3 * (m n ^ 3 / G n)
    filter_upwards [h.info.eventually (eventually_ge_atTop 0),
      hx.eventually (eventually_ge_atTop 0), he] with n hg hn hi
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hi 3) hg
  simpa only [mul_zero] using h.cube.const_mul (K ^ 3)

theorem CubicRange.add (h : CubicRange G m) (r : ℝ) :
    CubicRange G (fun n => m n + r) := by
  refine h.compare (K := 2) (tendsto_atTop_add_const_right _ r h.grow) ?_
  filter_upwards [h.grow.eventually (eventually_ge_atTop r)] with n hn using by linarith

theorem CubicRange.power (h : CubicRange G m) {i : ℕ} (hi : i ≤ 3) :
    Tendsto (fun n => m n ^ i / G n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h.cube
  · filter_upwards [h.info.eventually (eventually_ge_atTop 0),
      h.grow.eventually (eventually_ge_atTop 0)] with n hg hn using by positivity
  filter_upwards [h.info.eventually (eventually_ge_atTop 0),
    h.grow.eventually (eventually_ge_atTop 1)] with n hg hn
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hn hi) hg

theorem CubicRange.eventually_linear (h : CubicRange G m) (K : ℝ) :
    ∀ᶠ n in atTop, K * m n ≤ G n := by
  have ht := (h.power (show 1 ≤ 3 by decide)).const_mul K
  simp only [pow_one, mul_zero, ← mul_div_assoc] at ht
  filter_upwards [h.info.eventually (eventually_gt_atTop 0), ht.eventually_lt_const zero_lt_one]
    with n hg hn using ((div_lt_one hg).mp hn).le

theorem CubicRange.eventually_square (h : CubicRange G m) (K : ℝ) :
    ∀ᶠ n in atTop, K * m n ^ 2 ≤ G n := by
  have ht := (h.power (show 2 ≤ 3 by decide)).const_mul K
  simp only [mul_zero, ← mul_div_assoc] at ht
  filter_upwards [h.info.eventually (eventually_gt_atTop 0), ht.eventually_lt_const zero_lt_one]
    with n hg hn using ((div_lt_one hg).mp hn).le

theorem CubicRange.error (h : CubicRange G m) (K M : ℝ) :
    Tendsto (fun n => windowError K (G n) (m n) M) atTop (𝓝 0) := by
  have ht := (h.add M).cube.const_mul (2 * K)
  simpa only [windowError, mul_zero, sqrt_zero, add_zero] using ht.sqrt.add ht

end Rati.SLT.Switch
