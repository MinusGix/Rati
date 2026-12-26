/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPinCenter
import Rati.Condensation.ParityJointVariation

/-!
# Three bounds on the extra mass that a singleton can afford

Each set of constants bounds the two singleton terms by multiples of
the slope, and the joint slope by a multiple of the information. All
three checks reduce to rational inequalities and a logarithm bound
at a single endpoint.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {x y s C H K : ℝ}

private theorem mark_upper (h : High n) (hy : y ∈ Ioc (0 : ℝ) 0.14) :
    markCost n y ≤ 1.4 * y * (0.7 - log y) := by
  have a := mul_pos (add_pos zero_lt_one (corr_pos n)) hy.1
  have b := mul_le_mul_of_nonneg_right h.bound hy.1.le
  have c := binEntropy_strictMonoOn.monotoneOn
    (show (1+corr n)*y ∈ Icc (0 : ℝ) 2⁻¹ from ⟨a.le,by linarith only [b,hy.2]⟩)
    (show 1.4*y ∈ Icc (0 : ℝ) 2⁻¹ from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    (by linarith only [b])
  have p := mul_pos (by norm_num : (0 : ℝ) < 1.4) hy.1
  apply le_trans (c.trans (entropy_bounds ⟨p.le,by linarith [hy.2]⟩).2)
  rw [envelope_eq,log_mul (by norm_num) hy.1.ne']
  have g := log_le_log (by positivity) (show (2:ℝ)^4 ≤ 1.4^9 by norm_num)
  rw [log_pow,log_pow] at g
  norm_num only [Nat.cast_ofNat] at g
  exact mul_le_mul_of_nonneg_left (by linarith only [g,ln_two.1]) p.le

/-- Bounds at radius s. C prices a collision, H a missing flag, K the
gain from removing mass from the silent rectangle. -/
structure Window (s C H K : ℝ) : Prop where
  range : s ∈ Icc (0.02 : ℝ) 0.14
  c : 0 ≤ C
  h : 0 ≤ H
  k : 0 ≤ K
  gain : 2 * s ≤ (K-1) * (1-2*s) * (1-s)
  prices : ∀ {n : Noise}, High n → ∀ {y}, y ∈ Ioc (0 : ℝ) s →
    0 < sideSlope n y ∧ markCost n y ≤ C*y*sideSlope n y ∧
      lossFactor y ≤ H*sideSlope n y

private theorem window {l d : ℝ} (hs : s ∈ Icc (0.02 : ℝ) 0.14)
    (lo : l ≤ -log s) (hi : 1.16 * s ≤ (d - 1 / 12) * (1 - 1.4 * s))
    (lt : d < l) (hc : 1.4 ≤ C) (hh : 1 ≤ H) (hk : 0 ≤ K)
    (gain : 2 * s ≤ (K - 1) * (1 - 2 * s) * (1 - s))
    (c : 1.4 * (0.7 + l) ≤ C * (l - d)) (e : 1.52 + l ≤ H * (l - d)) :
    Window s C H K := by
  refine ⟨hs,by linarith,by linarith,hk,gain,?_⟩
  intro n h y hy
  have b := lo.trans (neg_le_neg (log_le_log hy.1 hy.2))
  have a := (h.slope_range hy (hs.2.trans (by norm_num)) hi).1
  refine ⟨by linarith only [a,b,lt],?_,?_⟩
  · have t := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr b)
    have z := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ C)
    refine (mark_upper h ⟨hy.1,hy.2.trans hs.2⟩).trans ?_
    have w : 1.4 * (0.7-log y) ≤ C * sideSlope n y := by linarith only [c,t,z]
    linarith only [mul_le_mul_of_nonneg_right w hy.1.le]
  unfold lossFactor
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr b),e,
    mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ H)]

theorem outer_window : Window 0.14 2.3 2.1 1.46 := by
  have a := log_cap (by norm_num : (0 : ℝ) < 0.14) 6 17 (by norm_num)
  norm_num only [Nat.cast_ofNat] at a
  apply window (l := 1.96) (d := 0.29) (lo := by linarith only [a]) <;> norm_num

theorem middle_window : Window 0.05 1.85 1.6 1.12 := by
  have a := log_cap (by norm_num : (0 : ℝ) < 0.05) 7 30 (by norm_num)
  norm_num only [Nat.cast_ofNat] at a
  apply window (l := 2.97) (d := 0.15) (lo := by linarith only [a]) <;> norm_num

theorem inner_window : Window 0.02 1.72 1.44 1.05 := by
  apply window (l := 3.9) (d := 0.11) (lo := log_small_cap) <;> norm_num

/-- A singleton bound relative to any positive reference mark. -/
theorem Window.extra_from {u : ℝ} (hu : 0 < u) (w : Window s C H K) (h : High n)
    (hx : 0 ≤ x) (hy : y ∈ Ioc (0 : ℝ) s) {e : ℝ} (he : 0 ≤ e)
    (cost : side n.p (2 * y) - x * markCost n y - lossFactor y * e ≤ side n.p (2 * u)) :
    y - u ≤ C*x*y + H*e := by
  rcases le_or_gt y u with le | lt
  · exact (sub_nonpos.mpr le).trans (add_nonneg (mul_nonneg (mul_nonneg w.c hx) hy.1.le)
      (mul_nonneg w.h he))
  obtain ⟨p,a,b⟩ := w.prices h hy
  have m := side_secant n hu lt.le (hy.2.trans (w.range.2.trans (by norm_num)))
  apply le_of_mul_le_mul_right _ p
  linarith only [m,cost,mul_le_mul_of_nonneg_left a hx,
    mul_le_mul_of_nonneg_right b he]

/-- Compare the singleton estimate with its value at the first pin. -/
theorem Window.extra (w : Window s C H K) (h : High n)
    (hx : 0 ≤ x) (hy : y ∈ Ioc (0 : ℝ) s) {e : ℝ} (he : 0 ≤ e)
    (cost : side n.p (2 * y) - x * markCost n y - lossFactor y * e ≤ pinScore n) :
    y - pinMass n ≤ C*x*y + H*e := by
  rw [← h.pinMass_cost] at cost
  exact w.extra_from h.pinMass_pos h hx hy he cost

end Rati.Condensation.NoisyParity.Masks.Weak
