/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogGaussian
import RatiSLT.ProbeInformation
import RatiSLTExamples.UniformSpeed

/-!
# The local likelihood for an unknown speed

Use the normalized signal u = √n n^(-α) x. The exact relative
likelihood on admissible signals extends to the real line with
an integrable Gaussian bound for every bounded set of scores.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open MeasureTheory Set Filter LogScale
open scoped Topology

/-- Half-log-odds scale at the critical speed. -/
def unitScale := decay (1 / 2)

def statistic (n : ℕ) := score (batch unitScale n) 0

def loss (n : ℕ) (u : ℝ) := divergence (fun _ : Fin n => unitScale n * u) 0 1

/-- The maximum changes only the extension outside |u| ≤ √n. -/
def localKernel (n : ℕ) (z u : ℝ) :=
  Real.exp (z * u - max (curvature * u ^ 2) (loss n u))

variable {n : ℕ} {u z M α : ℝ}

theorem unitScale_zero : Tendsto unitScale atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

theorem local_strength (hn : 1 ≤ n) (u : ℝ) :
    strength (fun _ : Fin n => unitScale n * u) = u ^ 2 := by
  have h := strength_critical_batch hn
  rw [strength_batch] at h
  simp only [strength, mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, unitScale, h, one_mul]

theorem continuous_localKernel (n : ℕ) (z : ℝ) : Continuous (localKernel n z) := by
  have hc : Continuous (loss n) := by
    have he : loss n = fun u => n * Real.log (Real.cosh (unitScale n * u)) := by
      ext u
      simp [loss, divergence, kl_choice_eq]
    rw [he]
    exact continuous_const.mul ((Real.continuous_cosh.comp
      (continuous_const.mul continuous_id')).log (fun _ => (Real.cosh_pos _).ne'))
  unfold localKernel
  fun_prop

theorem local_bound (n : ℕ) (hz : |z| ≤ M) (u : ℝ) :
    |localKernel n z u| ≤ envelope curvature M u :=
  envelope_bound curvature_pos hz (le_max_left _ _)

theorem loss_limit (u : ℝ) : Tendsto (fun n => loss n u) atTop (𝓝 (u ^ 2 / 2)) := by
  have hh := (((unitScale_zero.mul_const u).abs.pow 2).mul_const (u ^ 2)).div_const 2
  norm_num at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he := divergence_quadratic_error (d := fun _ : Fin n => unitScale n * u)
    (fun _ => le_rfl) (by norm_num : |(0 : ℝ)| ≤ 1) (by norm_num : |(1 : ℝ)| ≤ 1)
  rw [local_strength hn, sub_zero, one_pow, mul_one, mul_one, abs_sub_comm, abs_mul] at he
  rw [Real.norm_eq_abs]
  exact he

theorem local_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Z : ι → ℝ}
    (hn : Tendsto N l atTop) (hz : Tendsto Z l (𝓝 z)) (u : ℝ) :
    Tendsto (fun i => localKernel (N i) (Z i) u) l (𝓝 (kernel z u)) := by
  have hk := curvature_le_half
  have he : curvature * u ^ 2 ≤ u ^ 2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg u)]
  have h := (tendsto_const_nhds (x := curvature * u ^ 2)).max ((loss_limit u).comp hn)
  rw [max_eq_right he] at h
  exact ((hz.mul_const u).sub h).rexp

theorem local_relative (hn : 1 ≤ n) (ha : 0 ≤ α) (a : Fin n → Bool) (x t : ℝ)
    (hx : |x| ≤ 1) (he : unitScale n * Real.exp t = decay α n) :
    relative a α x = localKernel n (statistic n a) (Real.exp t * x) := by
  let d := fun _ : Fin n => unitScale n * (Real.exp t * x)
  have hd : ∀ i, |d i| ≤ 1 := by
    intro i
    rw [show d i = decay α n * x by unfold d; rw [← mul_assoc, he], abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (abs_decay_le_one ha hn)
  have hl := (divergence_bounds hd (by norm_num : |(0 : ℝ)| ≤ 1)
    (by norm_num : |(1 : ℝ)| ≤ 1)).1
  rw [show strength d = _ from local_strength hn (Real.exp t * x), sub_zero,
    one_pow, mul_one] at hl
  have h₀ : likelihood d a 0 = fair n a := by
    change likelihood d a 0 = ∏ i, choice 0 (a i)
    simp [likelihood]
  have h₁ : likelihood d a 1 = (family n x).law α a := by
    change likelihood d a 1 = likelihood (batch (decay α) n) a x
    simp [likelihood, d, ← mul_assoc, he, batch]
  have h₂ : score d 0 a = statistic n a * (Real.exp t * x) := by
    simp only [score, statistic, scoreTerm, d, batch, mul_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change curvature * (Real.exp t * x) ^ 2 ≤ loss n (Real.exp t * x) at hl
  rw [relative, ← h₁, ← h₀, likelihood_ratio, h₂, sub_zero, mul_one,
    localKernel, max_eq_right hl]
  rfl

end Rati.SLT.DiscountProbe.UnknownSpeed
