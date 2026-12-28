/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalMoment

/-! # Comparing the full signal report with direct moments

Use a bracket for the evidence factor to bound the denominator.
The lower error is controlled by the next even signal moment.
The upper error only uses multipliers of size at most w.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology
open ProductModel ScaleIdentity

variable {r ρ v p w : ℝ} {F : ℝ → ℝ}

variable (hc : Continuous F) (hf : ∀ x, 0 < F x) (hρ : 0 ≤ ρ)
  (hr : 0 ≤ r) (hv : 0 ≤ v)
include hc hf hρ hr hv

theorem multiplier_order :
    let X := v / (v * F 0 + direct F 1)
    let Y := r / (r * F 0 + mixture ρ F 1)
    (v * (1 + ρ * factor F) ≤ r → X ≤ Y) ∧ (r ≤ v * (1 + ρ * factor F) → Y ≤ X) := by
  have hd := direct_pos hc hf
  have hl := latent_pos hc hf
  have h₀ := hf 0
  have h₁ : 0 < v * F 0 + direct F 1 := by positivity
  have h₂ : 0 < r * F 0 + mixture ρ F 1 := by simp only [mixture, Pi.one_apply]; positivity
  have he : (1 + ρ * factor F) * direct F 1 = mixture ρ F 1 := by
    rw [add_mul, one_mul, mul_assoc, factor, div_mul_cancel₀ _ hd.ne']
    rfl
  dsimp only
  rw [div_le_div_iff₀ h₁ h₂, div_le_div_iff₀ h₂ h₁]
  constructor <;> intro hi <;>
    have hh := mul_le_mul_of_nonneg_right hi hd.le <;>
    rw [mul_assoc v, he] at hh <;> linarith only [hh]

variable (hp : 0 ≤ p) (hw : 0 < w) (hw' : w ≤ 1)
include hp hw hw'

theorem signal_lower (he : v * (1 + ρ * factor F) ≤ r) :
    signalBoost w ρ * scaledMoment v p F -
      ρ * ((w ^ 2)⁻¹ / 2) * scaledMoment v (p + 2) F ≤ r * signalMoment r ρ p F := by
  have hd := direct_pos hc hf
  have h₀ := hf 0
  have hh := (signalNumerator_bounds hc hf hρ hp hw hw').1
  have h₁ := (multiplier_order hc hf hρ hr hv).1 he
  have h₂ := (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ v / (v * F 0 + direct F 1) by positivity)).trans
    (mul_le_mul_of_nonneg_right h₁ (signalNumerator_nonneg hf hρ p))
  unfold signalMoment scaledMoment directMoment
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

theorem signal_upper (he : r ≤ v * (1 + ρ * factor F)) :
    r * signalMoment r ρ p F ≤ signalBoost w ρ * scaledMoment v p F +
      ρ * w ^ p * (shortEvidence F w / F 0) := by
  have hd := direct_pos hc hf
  have h₀ := hf 0
  have hh := (signalNumerator_bounds hc hf hρ hp hw hw').2
  have h₁ := (multiplier_order hc hf hρ hr hv).2 he
  have h₂ := mul_le_mul_of_nonneg_right h₁ (signalNumerator_nonneg hf hρ p)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ v / (v * F 0 + direct F 1) by positivity))
  have h₄ : v / (v * F 0 + direct F 1) ≤ 1 / F 0 :=
    (div_le_div_iff₀ (by positivity) h₀).mpr (by rw [one_mul]; exact le_add_of_nonneg_right hd.le)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (mul_nonneg
    (mul_nonneg hρ (Real.rpow_nonneg hw.le p))
    (shortEvidence_nonneg (fun x => (hf x).le) hw.le))
  unfold signalMoment scaledMoment directMoment
  simp only [div_eq_mul_inv] at h₃ h₅ ⊢
  linarith only [h₃, h₅]

end Rati.SLT.DiscountProbe.Atom
