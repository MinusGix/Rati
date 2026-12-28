/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScoreWindows
import Rati.Learning.PathLimits

/-! # Standardized scores on bounded information intervals

A logarithmic bound on the movement of the raw score implies that
on every fixed interval of information the standardized score moves
by less than any inverse power with exponent below one half.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {T S Z : ℕ → ℝ} {q a x y s t u v C : ℝ} {i n k : ℕ}

/-- Resolve the standardized score to within one unit at scale t^q.
The factor two also controls the change of scale during the interval. -/
def Slow (T Z : ℕ → ℝ) (q : ℝ) :=
  ∀ C : ℕ, ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C →
    T n ^ q ≤ 2 * T i ^ q ∧ T n ^ q * |Z n - Z i| ≤ 1

theorem Slow.neg (h : Slow T Z q) : Slow T (fun i => -Z i) q := by
  intro C
  filter_upwards [h C] with i hi n hn hu
  rw [neg_sub_neg, abs_sub_comm]
  exact hi n hn hu

theorem short_root (ht : 1 ≤ t) (hu : t ≤ u) (hv : u ≤ t + C) : √u - √t ≤ C := by
  have hp := zero_le_one.trans ht
  have hl := one_le_sqrt.mpr ht
  have hc : 0 ≤ C := by linarith only [hu, hv]
  rw [sub_le_iff_le_add]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [sq_sqrt hp, hv, mul_le_mul_of_nonneg_left hl hc, sq_nonneg C, hc]

private theorem movement (ht : 1 ≤ t) (hu : t ≤ u) (hv : u ≤ t + C)
    (hs : |s| / √t ≤ log t) (he : |v - s| ≤ log t) :
    |v / √u - s / √t| * √t ≤ (C + 1) * log t := by
  have hp := zero_lt_one.trans_le ht
  have hp' := hp.trans_le hu
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) (abs_nonneg _)).trans ?_
  have hr := sqrt_le_sqrt hu
  have hh := mul_le_mul (short_root ht hu hv) hs
    (div_nonneg (abs_nonneg _) (sqrt_nonneg _))
    (show 0 ≤ C by linarith only [hu, hv])
  have h₁ : |(√u - √t) * (s / √t)| ≤ C * log t := by
    rwa [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr), abs_div, abs_of_pos (sqrt_pos.mpr hp)]
  rw [show |v / √u - s / √t| * √u = |(v / √u - s / √t) * √u| by
      rw [abs_mul, abs_of_pos (sqrt_pos.mpr hp')],
    show (v / √u - s / √t) * √u = v - s - (√u - √t) * (s / √t) by field_simp; ring]
  exact (abs_sub _ _).trans (by linarith only [he, h₁])

private theorem slow_rate (hq : q < 1 / 2) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, 2 * t ^ q * ((C + 1) * log t) ≤ √t := by
  have he := ((isLittleO_log_rpow_rpow_atTop 1 (sub_pos.mpr hq)).tendsto_div_nhds_zero).const_mul
    (2 * (C + 1))
  simp only [mul_zero, rpow_one] at he
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    he.eventually (ge_mem_nhds zero_lt_one)] with t ht hu
  rw [rpow_sub ht, ← sqrt_eq_rpow, ← mul_div_assoc,
    div_le_iff₀ (by positivity), one_mul, le_div_iff₀ (by positivity)] at hu
  linarith only [hu]

theorem slow_of_log (hc : Clock T) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hz : ∀ᶠ i in atTop, |S i / √(T i)| ≤ log (T i))
    (hs : ∀ C : ℕ, ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C → |S n - S i| ≤ log (T i)) :
    Slow T (fun i => S i / √(T i)) q := by
  intro C
  filter_upwards [hc.grow.eventually (eventually_ge_atTop 1),
    hc.grow.eventually (eventually_ge_atTop (C : ℝ)),
    hc.grow.eventually (slow_rate hq.2 C), hz, hs C] with i hi hl hr he hh n hn hu
  have hp := hc.pos i
  have hm := hc.mono hn
  have hb : T n ^ q ≤ 2 * T i ^ q := by
    refine (rpow_le_rpow (hc.pos n).le
      (show T n ≤ 2 * T i by linarith only [hu, hl]) hq.1.le).trans ?_
    rw [mul_rpow zero_le_two hp.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le one_le_two
      (show q ≤ 1 by linarith only [hq.2])).trans_eq (rpow_one _)) (by positivity)
  refine ⟨hb, ?_⟩
  rw [abs_div, abs_of_pos (sqrt_pos.mpr hp)] at he
  have hd := movement hi hm hu he (hh n hn hu)
  rw [← mul_le_mul_iff_left₀ (sqrt_pos.mpr hp), mul_assoc, one_mul]
  exact (mul_le_mul hb hd (by positivity) (by positivity)).trans hr

end Rati.Learning.Tube
