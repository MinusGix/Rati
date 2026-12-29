/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadialDensity
import RatiSLT.FisherPosterior

/-! # Uniform decay of the posterior density away from the signal

This estimate is stronger than convergence of the posterior mass
of a fixed remote interval. It controls the likelihood averaged
over arbitrarily small intervals about zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Fisher
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w x y z r b c : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool} {n : ℕ}
  {g f : ℝ → ℝ}
open ProbabilityTheory
open ProductModel

theorem density_eq (hi : 0 < information d u) (hx : x ∈ ProductModel.unitInterval) (a : ι → Bool) :
    directDensity (likelihood d a) x =
      √(information d u) * kernel d a u 1 (readout d a u x) / ∫ z, kernel d a u 1 z := by
  rw [kernel_mass hi, kernel, point_readout hi, indicator_of_mem hx, directDensity, twice_direct]
  simp only [Pi.one_apply, one_mul]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (likelihood_pos _ _ _).ne',
    mul_div_mul_left _ _ (sqrt_pos.mpr hi).ne']

def awayBound (r t : ℝ) :=
  √t * exp (1 ^ 2 / (2 * curvature)) * exp (-(curvature / 2 * (r / 2) ^ 2) * t)

theorem away_zero (hr : 0 < r) : Tendsto (awayBound r) atTop (𝓝 0) := by
  have hp : 0 < curvature / 2 * (r / 2) ^ 2 := by have := curvature_pos; positivity
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) _ hp).mul_const
    (exp (1 ^ 2 / (2 * curvature)))
  rw [zero_mul] at he
  refine he.congr fun t => ?_
  rw [awayBound, ← sqrt_eq_rpow, mul_right_comm]

theorem away_le (hi : 0 < information d u) (hr : 0 < r)
    (hc : |center d a u - u| ≤ r / 2) (hx : r ≤ |x - u|) :
    √(information d u) * LogScale.envelope curvature 1 (readout d a u x) ≤
      awayBound r (information d u) := by
  have hh : r / 2 ≤ |x - center d a u| := by
    linarith only [hx, hc, abs_sub_le x (center d a u) u]
  rw [awayBound, LogScale.envelope, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [readout, mul_pow, sq_sqrt hi.le, neg_mul, neg_mul, neg_le_neg_iff]
  have ht := pow_le_pow_left₀ (half_pos hr).le hh 2
  rw [sq_abs] at ht
  rw [mul_right_comm (curvature / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht hi.le) (half_pos curvature_pos).le

namespace Regular
variable (h : Regular D A u)
include h

theorem density_away (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ ProductModel.unitInterval, r ≤ |x - u| →
      directDensity (likelihood (D n) (A n)) x < ε := by
  have hc := (h.center_limit.sub_const u).abs
  rw [sub_self, abs_zero] at hc
  have hh := h.evidence (LocalPrior.flat u)
  rw [Pi.one_apply, one_mul] at hh
  have ht := ((away_zero hr).comp h.grow).div hh (Local.mass_pos _).ne'
  rw [zero_div] at ht
  have hk := h.envelope (f := 1) (M := 1) (fun _ _ => by simp)
  filter_upwards [h.positive, hc.eventually (gt_mem_nhds (half_pos hr)),
    hh.eventually (lt_mem_nhds (Local.mass_pos _)), ht.eventually (gt_mem_nhds he), hk]
    with n hi hv hm hb hf x hx hxu
  rw [density_eq hi hx]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hm.le) hb
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((hf _).trans_eq (one_mul _))) (sqrt_nonneg _)).trans (away_le hi hr hv.le hxu)

theorem slice_small (hu : u ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ |u| / 2 → sliceWeight (likelihood (D n) (A n)) x ≤ ε := by
  filter_upwards [h.density_away (half_pos (abs_pos.mpr hu)) (half_pos he)] with n hh x hx
  refine (sliceWeight_small (continuous_likelihood _ _) hx (c := ε / 2) ?_).trans_eq (by ring)
  intro v hv
  have hm : v ∈ ProductModel.unitInterval := abs_le.mp (hv.trans
    ((half_le_self (abs_nonneg _)).trans h.interior.le))
  apply (hh v hm ?_).le
  linarith only [hv, abs_sub_abs_le_abs_sub u v, abs_sub_comm u v]

end Regular
end Rati.SLT.DiscountProbe.Fisher
