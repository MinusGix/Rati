/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FixedResponseTests
import RatiSLT.SaturatingResponse
import RatiSLT.ScoreRemainder

/-! # Saturating sign means under a bounded coefficient law

The uniform bounds only use the first two coefficients. The reward
and amplitude need not be separately bounded. Both signs of the
reward and the whole zero-product fiber are allowed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan BinaryEvidence.HistoryModel
open scoped ENNReal Topology

variable {p y z B : ℝ} {d : ℕ → ℝ}

theorem curve_bound (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |curve p y z| ≤ |p| * z := by
  rw [curve, abs_div, abs_mul, abs_of_nonneg hz, abs_of_nonneg (by positivity : 0 ≤ 1 + y * z)]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

/-- The odd link contributes no quadratic term. -/
def linkError (p y z : ℝ) := (Real.tanh (curve p y z) - curve p y z) / z ^ 2

theorem linkError_bound (hy : 0 ≤ y) (hz : 0 < z) :
    |linkError p y z| ≤ |p| ^ 3 * z := by
  rw [linkError, abs_div, abs_of_nonneg (sq_nonneg z)]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (Local.tanh_cubic _).trans ?_
  rw [← sq_abs, ← pow_succ]
  exact (pow_le_pow_left₀ (abs_nonneg _) (curve_bound hy hz.le) 3).trans_eq (by ring)

theorem linkError_limit (hy : 0 ≤ y) (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ n, 0 < d n) :
    Tendsto (fun n => linkError p y (d n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (linkError_bound hy (hp n)))
  simpa only [mul_zero] using hd.const_mul (|p| ^ 3)

def secondRatio (p y z : ℝ) := (Real.tanh (curve p y z) - p * z) / z ^ 2

theorem secondRatio_eq (hy : 0 ≤ y) (hz : 0 < z) :
    secondRatio p y z = linkError p y z - p * y / (1 + y * z) := by
  unfold secondRatio linkError curve
  field_simp
  ring

theorem secondRatio_bound (hy : 0 ≤ y) (hz : z ∈ Ioc (0 : ℝ) 1)
    (hp : |p| ≤ B) (hq : |p * y| ≤ B) :
    |secondRatio p y z| ≤ B ^ 3 + B := by
  have hz0 := hz.1
  rw [secondRatio_eq hy hz.1]
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (linkError_bound hy hz.1).trans
      ((mul_le_of_le_one_right (by positivity) hz.2).trans (pow_le_pow_left₀ (abs_nonneg _) hp _))
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + y * z)]
  exact (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (by positivity))).trans hq

theorem secondRatio_limit (hy : 0 ≤ y) (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ n, 0 < d n) :
    Tendsto (fun n => secondRatio p y (d n)) atTop (𝓝 (-(p * y))) := by
  have hs := ((hd.const_mul y).const_add 1)
  have ht := (linkError_limit (p := p) hy hd hp).sub
    (tendsto_const_nhds (x := p * y) |>.div hs (by simp))
  simp only [mul_zero, add_zero, div_one, zero_sub] at ht
  exact ht.congr fun n => (secondRatio_eq hy (hp n)).symm

theorem firstRatio_limit (hy : 0 ≤ y) (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ n, 0 < d n) :
    Tendsto (fun n => Real.tanh (curve p y (d n)) / d n) atTop (𝓝 p) := by
  have ht := ((secondRatio_limit (p := p) hy hd hp).mul hd).add_const p
  rw [mul_zero, zero_add] at ht
  refine ht.congr fun n => ?_
  have hn := hp n
  unfold secondRatio
  field_simp
  ring

end Rati.SLT.DiscountProbe.Saturating
