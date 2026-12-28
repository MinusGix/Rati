/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductOdds

/-! # The null, direct and latent reward models

Their prior odds are r : 1 : ρ. The likelihood depends only on
the observable signal, which is zero in the null model. The identity
for the cost of model averaging holds before any data-law assumption.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set

variable {F : ℝ → ℝ} {r ρ U : ℝ}

/-- Direct model probability in the two-model comparison with the null. -/
def slab (r : ℝ) (F : ℝ → ℝ) := direct F 1 / (r * F 0 + direct F 1)

/-- Model-averaged posterior squared reward, including the null. -/
def withNull (r ρ : ℝ) (F : ℝ → ℝ) :=
  mixture ρ F (fun _ x => x ^ 2) / (r * F 0 + mixture ρ F 1)

theorem directCost_pos (hF : Continuous F) (hf : ∀ x, 0 < F x) : 0 < directCost F := by
  refine div_pos (div_pos ?_ zero_lt_two) (direct_pos hF hf)
  exact unit_integral_pos (g := fun x => x ^ 2 * F x) (by fun_prop)
    (fun x => mul_nonneg (sq_nonneg x) (hf x).le)
    (fun x hx => mul_pos (by positivity) (hf x))

variable (hF : Continuous F) (hf : ∀ x, 0 < F x) (hr : 0 ≤ r)
include hF hf hr

theorem slab_mem : slab r F ∈ Ioc (0 : ℝ) 1 := by
  have hd := direct_pos hF hf
  have h₀ := hf 0
  exact ⟨div_pos hd (by positivity), (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left (mul_nonneg hr h₀.le))⟩

theorem without_latent : withNull r 0 F = slab r F * directCost F := by
  have hd := direct_pos hF hf
  simp only [withNull, mixture, Pi.one_apply, zero_mul, add_zero, slab, directCost]
  have h₀ := hf 0
  field_simp

theorem dilution (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (1 + ρ * (slab r F * factor F)) * withNull r ρ F =
      withNull r 0 F + ρ / 2 * (slab r F - withNull r 0 F) := by
  have hd := direct_pos hF hf
  have hl := latent_pos hF hf
  have h₀ := hf 0
  have he : latent F (fun x => x ^ 2) = (direct F 1 - direct F (fun x => x ^ 2)) / 2 := by
    linarith only [square_identity hF]
  simp only [withNull, mixture, Pi.one_apply, zero_mul, add_zero, slab, factor, he]
  field_simp
  ring

theorem withNull_pos (hρ : 0 ≤ ρ) : 0 < withNull r ρ F := by
  have hd := direct_pos hF hf
  have hl := latent_pos hF hf
  have h₀ := hf 0
  have h₁ := (lt_div_iff₀ hd).mp (directCost_pos hF hf)
  have h₂ := (lt_div_iff₀ hl).mp (latentCost_pos hF hf)
  rw [zero_mul] at h₁ h₂
  simp only [withNull, mixture, Pi.one_apply]
  positivity

/-- These linear bounds can be integrated without assuming that
posterior model probabilities and conditional costs are independent. -/
theorem withNull_bounds_slab (hρ : 0 ≤ ρ) (hu : slab r F * factor F ≤ U) :
    let A := withNull r ρ F
    let Y := withNull r 0 F
    Y + ρ / 2 * (slab r F - Y) ≤ (1 + ρ * U) * A ∧ A ≤ Y + ρ / 2 * slab r F := by
  have h := dilution hF hf hr ρ hρ
  have hs := slab_mem hF hf hr
  have hk := factor_pos hF hf
  have ha := withNull_pos hF hf hr hρ
  dsimp only
  constructor
  · rw [← h]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      hu hρ)) ha.le
  · have hp : 1 ≤ 1 + ρ * (slab r F * factor F) :=
      le_add_of_nonneg_right (mul_nonneg hρ (mul_nonneg hs.1.le hk.le))
    refine (le_mul_of_one_le_left ha.le hp).trans ?_
    rw [h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _
      (withNull_pos hF hf hr le_rfl).le) (by positivity))

theorem withNull_bounds (hρ : 0 ≤ ρ) (hu : factor F ≤ U) :
    let A := withNull r ρ F
    let Y := withNull r 0 F
    Y + ρ / 2 * (slab r F - Y) ≤ (1 + ρ * U) * A ∧ A ≤ Y + ρ / 2 * slab r F := by
  exact withNull_bounds_slab hF hf hr hρ
    ((mul_le_of_le_one_left (factor_pos hF hf).le (slab_mem hF hf hr).2).trans hu)

end Rati.SLT.ProductModel
