/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductFloor
import RatiSLT.ProductAtom
import RatiSLT.ModelEffect

/-! # Uniform control of the relative effect of latent weight

Even when the full cost is lower than the baseline, the signed effect
is close to the simple transition fraction in mean absolute error.
The pointwise majorant below does not involve either prior weight.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set ScaleIdentity DiscountProbe

variable {F : ℝ → ℝ} {I : Type*} [Fintype I] {d : I → ℝ}

variable {r ρ : ℝ}

private theorem gap_algebra {D M q : ℝ} (hd : 0 < D) (hu : D < 1)
    (hm : 0 ≤ M) (hq : 0 ≤ q) :
    |D * (1 + 2 * q * M) / (D + q * (1 - D)) - D / (D + q)| ≤
      D + 2 * M * D / (1 - D) := by
  have hh := sub_pos.mpr hu
  let a := D + q * (1 - D)
  have ha : 0 < a := by unfold a; positivity
  have he : D * (1 + 2 * q * M) / a - D / (D + q) =
      D * (q * D / ((D + q) * a)) + 2 * M * D * q / a := by
    field_simp
    unfold a
    ring
  rw [he, abs_of_nonneg (by positivity)]
  refine add_le_add (mul_le_of_le_one_right hd.le ((div_le_one (by positivity)).mpr ?_)) ?_
  · exact mul_le_mul (le_add_of_nonneg_left hd.le)
      (le_add_of_nonneg_right (mul_nonneg hq hh.le)) hd.le (by positivity)
  rw [div_le_div_iff₀ ha hh, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd.le) (by positivity)

theorem effect_eq (hc : Continuous F) (hp : ∀ x, 0 < F x) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    ModelEffect.change (withNull r 0 F) (withNull r ρ F) =
      1 - directCost F * (1 + ρ * (slab r F * factor F)) /
        (directCost F + ρ / 2 * (1 - directCost F)) := by
  have hs := (slab_mem hc hp hr).1
  have hk := factor_pos hc hp
  have h := dilution hc hp hr ρ hρ
  rw [without_latent hc hp hr] at h
  have hu := sub_pos.mpr (directCost_lt_one hc hp)
  have hd := directCost_pos hc hp
  have ha := withNull_pos hc hp hr hρ
  rw [ModelEffect.change, without_latent hc hp hr]
  congr 1
  rw [div_eq_div_iff ha.ne' (by positivity)]
  linear_combination -directCost F * h

theorem effect_bound (hc : Continuous F) (hp : ∀ x, 0 < F x) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    |ModelEffect.change (withNull r 0 F) (withNull r ρ F) -
      ModelEffect.fraction ρ (directCost F)| ≤ (1 + (latentCost F)⁻¹) * directCost F := by
  have hs := slab_mem hc hp hr
  have hk := factor_pos hc hp
  have hd := directCost_pos hc hp
  have hu := directCost_lt_one hc hp
  have he := gap_algebra hd hu (mul_nonneg hs.1.le hk.le) (div_nonneg hρ zero_le_two)
  have hf : 1 - ModelEffect.fraction ρ (directCost F) =
      directCost F / (directCost F + ρ / 2) := by
    rw [ModelEffect.fraction_compl hρ hd]
    field_simp
  rw [effect_eq hc hp hr hρ, sub_right_comm, hf, abs_sub_comm]
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he
  refine he.trans ?_
  have hl := latentCost_pos hc hp
  rw [← factor_identity hc hp, add_mul, one_mul, inv_mul_eq_div]
  refine add_le_add le_rfl ?_
  field_simp
  exact hs.2

/-- All-record bound with the same right side for all prior odds. -/
theorem probe_gap (hd : ∀ i, |d i| ≤ 1) (a : I → Bool) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    let F := likelihood d a
    |ModelEffect.change (withNull r 0 F) (withNull r ρ F) -
      ModelEffect.fraction ρ (directCost F)| ≤
        (2 + Real.log (2 + strength d) + 4 * Real.exp (1/2)) * directCost F := by
  intro F
  have hc : Continuous F := continuous_likelihood d a
  have hp : ∀ x, 0 < F x := likelihood_pos d a
  have he := (inv_le_iff_one_le_mul₀ (latentCost_pos hc hp)).mpr (probe_floor hd a)
  exact (effect_bound hc hp hr hρ).trans
    (mul_le_mul_of_nonneg_right (by linarith only [he]) (directCost_pos hc hp).le)

end Rati.SLT.ProductModel
