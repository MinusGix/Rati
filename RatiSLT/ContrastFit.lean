/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ContrastRisk

/-!
# Joint reconstruction from rounded binary contrasts

Minimize the residual on a compact parameter set. Any nonnegative
loss separated by the contrasts then has a uniform second moment
bound. This allows losses measuring a pair of coordinates together.
-/

noncomputable section
namespace Rati.SLT.BinaryRegression.Contrast

open Rati.Learning DiscountProbe Finset Set

variable {W ι J : Type*} [TopologicalSpace W] [Fintype ι] [Fintype J]
  {S : Set W} {v : W → ι → ℝ} {d : J → ι → ℝ} {s : ℝ} {x : W}

theorem continuous_residual (hv : Continuous v) (d : J → ι → ℝ) (b : J → ℝ) :
    Continuous fun w => residual d (v w) b := by
  unfold residual drift
  simp only [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch := intro; exact (Real.cosh_pos _).ne')

variable (hS : IsCompact S) (hne : S.Nonempty) (hv : Continuous v)

def closest (d : J → ι → ℝ) (b : J → ℝ) :=
  (hS.exists_isMinOn hne (continuous_residual hv d b).continuousOn).choose

theorem closest_mem (d : J → ι → ℝ) (b : J → ℝ) : closest hS hne hv d b ∈ S :=
  (hS.exists_isMinOn hne (continuous_residual hv d b).continuousOn).choose_spec.1

theorem closest_le (hx : x ∈ S) (d : J → ι → ℝ) (b : J → ℝ) :
    residual d (v (closest hS hne hv d b)) b ≤ residual d (v x) b :=
  (hS.exists_isMinOn hne (continuous_residual hv d b).continuousOn).choose_spec.2 hx

theorem fitted_error {u z : ι → ℝ} {g : ℝ} {b : J → ℝ} (hs : 0 < s)
    (hg : 0 ≤ g) (he : ∃ j, s * g ≤ |drift u (d j) - drift z (d j)|)
    (hz : residual d z b ≤ residual d u b)
    (a : ι → Bool) (hb : ∀ j, |b j - observe d a j| ≤ 1) :
    g ^ 2 ≤ 8 * ((∑ j, projection u (d j) a ^ 2) + Fintype.card J) / s ^ 2 := by
  obtain ⟨j, hj⟩ := he
  have ht := abs_sub_le (drift u (d j)) (b j) (drift z (d j))
  rw [abs_sub_comm (drift u (d j)) (b j)] at ht
  have hu : s * g ≤ 2 * residual d u b := by
    rw [two_mul]
    exact (hj.trans ht).trans (add_le_add (residual_ge d u b j)
      ((residual_ge d z b j).trans hz))
  rw [le_div_iff₀' (sq_pos_of_pos hs), ← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hs.le hg) hu 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (residual_approx_sq u a hb)
    (by norm_num : 0 ≤ (2 : ℝ) ^ 2)).trans_eq
    (by ring)

variable {G : W → W → ℝ}
  (hs : 0 < s) (hx : x ∈ S) (hg : ∀ y ∈ S, 0 ≤ G x y)
  (he : ∀ y ∈ S, ∃ j, s * G x y ≤ |drift (v x) (d j) - drift (v y) (d j)|)

include hs hx hg he

theorem closest_error (a : ι → Bool) {b : J → ℝ} (hb : ∀ j, |b j - observe d a j| ≤ 1) :
    G x (closest hS hne hv d b) ^ 2 ≤
      8 * ((∑ j, projection (v x) (d j) a ^ 2) + Fintype.card J) / s ^ 2 := by
  have hy := closest_mem hS hne hv d b
  exact fitted_error hs (hg _ hy) (he _ hy) (closest_le hS hne hv hx d b) a hb

theorem closest_risk [DecidableEq ι] {B : (ι → Bool) → J → ℝ}
    (hb : ∀ a j, |B a j - observe d a j| ≤ 1) :
    (law (v x)).expect (fun a => G x (closest hS hne hv d (B a)) ^ 2) ≤
      8 * ((∑ j, strength (d j)) + Fintype.card J) / s ^ 2 := by
  refine ((law (v x)).expect_mono (fun a =>
    closest_error hS hne hv hs hx hg he a (hb a))).trans ?_
  simp_rw [div_eq_mul_inv]
  rw [ProbDist.expect_mul_const, ProbDist.expect_const_mul, ProbDist.expect_add,
    ProbDist.expect_const, ProbDist.expect_sum _ (fun j a => projection (v x) (d j) a ^ 2)]
  gcongr 8 * (?_ + _) * _
  exact sum_le_sum fun j _ => projection_moment_le (v x) (d j)

end Rati.SLT.BinaryRegression.Contrast
