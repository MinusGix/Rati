/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeMomentRatio

/-! # Gaussian equivalents for every fixed even moment

Absolute approximation of the scaled moment implies a relative
one even for a moving standardized score. The normal denominator
is at least one by a supporting line at unit squared reward.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open ProductModel Filter Set ScaleIdentity
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ}
  {D : Design} {a : (n : ℕ) → Fin n → Bool} {m : ℕ}
  {g w h v : ℝ → ℝ} {s t u c C q : ℝ}
open MeasureTheory ProbabilityTheory

def evenNormal (m : ℕ) (z : ℝ) := ∫ u, u ^ (2 * m) ∂gaussianReal z 1

theorem evenNormal_one (z : ℝ) : evenNormal 1 z = 1 + z ^ 2 := normal_second z

theorem evenNormal_lower (m : ℕ) (z : ℝ) : 1 ≤ evenNormal m z := by
  have hi : Integrable (fun u : ℝ => u ^ (2 * m)) (gaussianReal z 1) := by
    have hm := (memLp_id_gaussianReal' (μ := z) (v := 1) (↑(2 * m : ℕ))
      (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    simpa only [id_eq, Real.norm_eq_abs, pow_mul, sq_abs] using hm
  have hs : Integrable (fun u : ℝ => u ^ 2) (gaussianReal z 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hc : Integrable (fun _ => (1 : ℝ)) (gaussianReal z 1) := integrable_const _
  have ht : Integrable (fun u : ℝ => (m : ℝ) * (u ^ 2 - 1)) (gaussianReal z 1) :=
    (hs.sub hc).const_mul (m : ℝ)
  have he := integral_mono (hc.add ht) hi (fun u => by
    simp only [Pi.add_apply, pow_mul]
    simpa only [add_sub_cancel] using
      one_add_mul_le_pow (show -2 ≤ u ^ 2 - 1 by nlinarith [sq_nonneg u]) m)
  simp only [Pi.add_apply] at he
  rw [integral_add hc ht, integral_const_mul, integral_sub hs hc, normal_second, integral_const,
    probReal_univ, one_smul] at he
  exact (show (1 : ℝ) ≤ 1 + m * (1 + z ^ 2 - 1) by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg z)]).trans he

theorem even_observable (m : ℕ) : Observable (fun u => u ^ (2 * m)) :=
  Observable.of_polynomial (by fun_prop) (Continuous.integrableOn_Icc (by fun_prop)) (2 * m)
    (C := 1) fun _ _ => by rw [abs_pow, one_mul]

theorem even_report (d : ι → ℝ) (u : ι → Bool) (m : ℕ) :
    report d (tilt d u) (fun x => x ^ (2 * m)) =
      time d ^ m * evenMean (likelihood d u) m := by
  rw [report_eq, evenMean, ← directMean_mul]
  simp only [mul_pow, pow_mul, root_sq, directMean, evenWeight]

theorem SublogScore.even_limit (hs : SublogScore D a) (m : ℕ) :
    Tendsto (fun n => time (D n) ^ m * evenMean (likelihoods D a n) m -
      evenNormal m (tilt (D n) (a n))) atTop (𝓝 0) := by
  simpa only [even_report, likelihoods, evenNormal] using hs.report_zero (even_observable m)

theorem SublogScore.even_relative (hs : SublogScore D a) (m : ℕ) :
    Tendsto (fun n => time (D n) ^ m * evenMean (likelihoods D a n) m /
      evenNormal m (tilt (D n) (a n))) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hs.even_limit m) _ he] with n hn
  have hh := evenNormal_lower m (tilt (D n) (a n))
  have hp := zero_lt_one.trans_le hh
  rw [Real.dist_eq, sub_zero] at hn
  rw [Real.dist_eq, div_sub_one hp.ne', abs_div, abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) hh).trans_lt hn

end Rati.SLT.DiscountProbe.Local
