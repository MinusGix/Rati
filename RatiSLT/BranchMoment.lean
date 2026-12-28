/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalComparison

/-! # Contributions from the direct branch of the full posterior

The denominator includes the null, direct and latent models. The
numerator uses the direct branch only. These moments isolate a common
record law shared by different reward powers.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology
open ProductModel ScaleIdentity

variable {r ρ v p w : ℝ} {F : ℝ → ℝ}

def branchMoment (r ρ p : ℝ) (F : ℝ → ℝ) :=
  direct F (fun x => |x| ^ p) / (r * F 0 + mixture ρ F 1)

def branchMultiplier (r ρ : ℝ) (F : ℝ → ℝ) := r / (r * F 0 + mixture ρ F 1)

theorem branch_eq (r ρ p : ℝ) (F : ℝ → ℝ) :
    r * branchMoment r ρ p F = branchMultiplier r ρ F * direct F (fun x => |x| ^ p) := by
  unfold branchMoment branchMultiplier
  ring

theorem branch_zero (r ρ : ℝ) (F : ℝ → ℝ) :
    r * branchMoment r ρ 0 F = branchMultiplier r ρ F * direct F 1 := by
  simp only [branch_eq, Real.rpow_zero, Pi.one_def]

theorem branch_reward (hc : Continuous F) (r ρ : ℝ) (hp : 0 < p) :
    fullMoment r ρ p F =
      ρ / p * branchMoment r ρ 0 F + (1 - ρ / p) * branchMoment r ρ p F := by
  simp only [fullMoment, branchMoment, mixture, Real.rpow_zero, Pi.one_def]
  have he := moment_identity hp.le hc
  rw [Pi.one_def] at he
  rw [← he]
  field_simp
  ring

variable (hc : Continuous F) (hf : ∀ x, 0 < F x) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
  (hp : 0 ≤ p) (hv : 0 ≤ v)
include hc hf hr hρ

theorem multiplier_mem : branchMultiplier r ρ F ∈ Icc (0 : ℝ) (1 / F 0) := by
  have hd := direct_pos hc hf
  have hl := latent_pos hc hf
  have h₀ := hf 0
  simp only [branchMultiplier, mixture, Pi.one_apply]
  exact ⟨by positivity, (div_le_div_iff₀ (by positivity) h₀).mpr
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))⟩

omit hr hρ in
theorem branch_power_pos (hp : 0 ≤ p) : 0 < direct F (fun x => |x| ^ p) := by
  rcases hp.eq_or_lt with he | he
  · simpa only [← he, Real.rpow_zero, Pi.one_def] using direct_pos hc hf
  exact direct_power_pos hc hf he

include hp hv

theorem branch_lower (he : v * (1 + ρ * factor F) ≤ r) :
    scaledMoment v p F ≤ r * branchMoment r ρ p F := by
  rw [branch_eq, scaledMoment, directMoment, ← mul_div_assoc, mul_comm v, mul_div_assoc,
    mul_comm _ (v / _)]
  exact mul_le_mul_of_nonneg_right ((multiplier_order hc hf hρ hr hv).1 he)
    (branch_power_pos hc hf hp).le

theorem branch_upper (he : r ≤ v * (1 + ρ * factor F)) :
    r * branchMoment r ρ p F ≤ scaledMoment v p F := by
  rw [branch_eq, scaledMoment, directMoment, ← mul_div_assoc, mul_comm v, mul_div_assoc,
    mul_comm _ (v / _)]
  exact mul_le_mul_of_nonneg_right ((multiplier_order hc hf hρ hr hv).2 he)
    (branch_power_pos hc hf hp).le

omit hr hρ in
theorem scaled_le : scaledMoment v p F ≤ v := by
  have hd := direct_pos hc hf
  have h₀ := hf 0
  have hh : direct F (fun x => |x| ^ p) ≤ direct F 1 := by
    linarith only [moment_identity hp hc, mul_nonneg hp (latent_power_pos hp hc hf).le]
  exact mul_le_of_le_one_right hv ((div_le_one (by positivity)).mpr
    (hh.trans (le_add_of_nonneg_left (mul_nonneg hv h₀.le))))

end Rati.SLT.DiscountProbe.Atom
