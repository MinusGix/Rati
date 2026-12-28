/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalObservable

/-! # A fourth-power error bound at the exact information scale

Set B = ∑ dᵢ² and Q = ∑ dᵢ⁴. In the coordinate u = √B x the
relative quadratic error in the log likelihood contributes Q/B².
The truncation outside the reward interval costs another 1/B²
under the same quartic envelope.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u v t r : ℝ}
  {g : ℝ → ℝ} {D : Design} {a : ι → Bool}

def fourthStrength (d : ι → ℝ) := ∑ i, d i ^ 4

theorem fourth_nonneg (d : ι → ℝ) : 0 ≤ fourthStrength d :=
  Finset.sum_nonneg fun _ _ => by positivity

def precision (d : ι → ℝ) := strength d ^ 2 / (1 + fourthStrength d)

theorem precision_pos (ht : 0 < strength d) : 0 < precision d :=
  div_pos (sq_pos_of_pos ht) (add_pos_of_pos_of_nonneg zero_lt_one (fourth_nonneg d))

theorem divergence_fourth (d : ι → ℝ) (v : ℝ) :
    strength d * v ^ 2 / 2 - divergence d 0 v ≤ fourthStrength d * v ^ 4 / 2 := by
  unfold strength divergence fourthStrength
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := (abs_le.mp (divergence_zero_error (d := fun _ : Unit => (1 : ℝ))
    (by simp) (d i * v))).2
  simp only [strength, divergence, Finset.univ_unique, Finset.sum_singleton, one_pow, one_mul,
    mul_zero] at hh
  rw [mul_zero]
  linarith only [hh]

theorem exact_quadratic (ht : 0 < strength d) (u : ℝ) :
    let D := divergence d 0 (u / √(strength d))
    D ≤ u ^ 2 / 2 ∧ precision d * (u ^ 2 / 2 - D) ≤ u ^ 4 := by
  intro D
  have hs : strength d * (u / √(strength d)) ^ 2 = u ^ 2 := by
    rw [div_pow, Real.sq_sqrt ht.le, mul_div_cancel₀ _ ht.ne']
  have he := divergence_fourth d (u / √(strength d))
  rw [hs, div_pow, show √(strength d) ^ 4 = strength d ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt ht.le]] at he
  constructor
  · have hh := divergence_upper d 0 (u / √(strength d))
    rwa [sub_zero, hs] at hh
  refine (mul_le_mul_of_nonneg_left he (precision_pos ht).le).trans ?_
  have hq := fourth_nonneg d
  rw [precision]
  field_simp
  nlinarith only [show 0 ≤ u ^ 4 by positivity, mul_nonneg hq (show 0 ≤ u ^ 4 by positivity)]

theorem exact_weight_error (hd : ∀ i, |d i| ≤ 1) (ht : 0 < strength d)
    (hz : |z| ≤ M) (u : ℝ) :
    precision d * |weightAtScale d √(strength d) z u - LogScale.kernel z u| ≤ testWeight M u := by
  have hr := Real.sqrt_pos.mpr ht
  have hp := precision_pos ht
  refine le_trans (b := u ^ 4 * LogScale.envelope (curvature / 2) M u) ?_
    (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg u])
      (by unfold LogScale.envelope; positivity))
  by_cases hu : |u| ≤ √(strength d)
  · let D := divergence d 0 (u / √(strength d))
    let L := Real.exp (z * u - D)
    have hx : |u / √(strength d)| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact hu
    have hl : curvature / 2 * u ^ 2 ≤ D := by
      have h := (divergence_bounds hd (u := 0) (by simp) hx).1
      rw [sub_zero, mul_assoc, div_pow, Real.sq_sqrt ht.le, mul_div_cancel₀ _ ht.ne'] at h
      linarith only [h, mul_nonneg curvature_pos.le (sq_nonneg u)]
    have he : L ≤ LogScale.envelope (curvature / 2) M u :=
      (le_abs_self L).trans (LogScale.envelope_bound (half_pos curvature_pos) hz hl)
    have h₁ : LogScale.kernel z u ≤ L :=
      Real.exp_le_exp.mpr (sub_le_sub_left (exact_quadratic ht u).1 _)
    have h₂ : L - LogScale.kernel z u ≤ (u ^ 2 / 2 - D) * L := by
      have hk : Real.exp (D - u ^ 2 / 2) * L = LogScale.kernel z u := by
        unfold LogScale.kernel L
        rw [← Real.exp_add]
        congr 1
        ring
      have hL : 0 < L := Real.exp_pos _
      linarith only [hk, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (D - u ^ 2 / 2)) hL.le]
    rw [weightAtScale, Set.indicator_of_mem hu, abs_of_nonneg (sub_nonneg.mpr h₁)]
    refine (mul_le_mul_of_nonneg_left h₂ hp.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (exact_quadratic ht u).2 he (Real.exp_pos _).le (by positivity)
  have hs : strength d ≤ u ^ 2 := by
    have he := pow_le_pow_left₀ hr.le (le_of_not_ge hu) 2
    rwa [Real.sq_sqrt ht.le, sq_abs] at he
  have hq : precision d ≤ u ^ 4 := by
    refine (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (fourth_nonneg d))).trans ?_
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ ht.le hs _
  rw [weightAtScale, Set.indicator_of_notMem hu, zero_sub, abs_neg]
  exact mul_le_mul hq (kernel_envelope hz u) (abs_nonneg _) (by positivity)

end Rati.SLT.DiscountProbe.Local
