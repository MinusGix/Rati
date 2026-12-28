/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BranchMoment
import RatiSLT.ProductLog

/-! # Isolating the logarithmic correction to the non-null mass

Subtract log(1/w) times direct evidence from latent evidence.
A positive moment bounds the remainder from below and a multiplier
interval of width w bounds it from above. Both bounds keep the full
empirical likelihood.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology
open ProductModel ScaleIdentity

variable {r ρ v p w : ℝ} {F : ℝ → ℝ}

def centeredEvidence (w : ℝ) (F : ℝ → ℝ) := latent F 1 + Real.log w * direct F 1

def centeredMoment (r ρ w : ℝ) (F : ℝ → ℝ) :=
  branchMultiplier r ρ F * centeredEvidence w F

theorem centered_identity (r ρ w : ℝ) (F : ℝ → ℝ) :
    r * signalMoment r ρ 0 F =
      signalBoost w ρ * (r * branchMoment r ρ 0 F) + ρ * centeredMoment r ρ w F := by
  rw [signalMoment_zero, nonnull, branch_zero, centeredMoment, branchMultiplier,
    centeredEvidence, signalBoost]
  simp only [mixture, Pi.one_def, Pi.one_apply]
  ring

private theorem tangent_log {x : ℝ} (hx : x ≠ 0) (hw : 0 < w) (p : ℝ) :
    1 - |x| ^ p / w ^ p ≤ p * (Real.log w - Real.log x) := by
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hx) hw) p)
  rw [Real.log_rpow (div_pos (abs_pos.mpr hx) hw), Real.log_div (abs_pos.mpr hx).ne' hw.ne',
    Real.log_abs, Real.div_rpow (abs_nonneg _) hw.le] at hh
  linarith only [hh]

variable (hc : Continuous F) (hf : ∀ x, 0 < F x) (hw : 0 < w) (hp : 0 < p)
include hc hf hw hp

theorem centered_lower :
    (direct F 1 - direct F (fun x => |x| ^ p) / w ^ p) / p ≤ centeredEvidence w F := by
  have h₁ : Integrable F (volume.restrict ProductModel.unitInterval) := hc.integrableOn_Icc
  have h₂ : Integrable (fun x => |x| ^ p * F x) (volume.restrict ProductModel.unitInterval) :=
    (continuous_signalTilt hp.le hc).integrableOn_Icc
  have h₃ := log_mul_integrable hc
  have h₄ : Integrable (fun x => Real.log w * F x - Real.log x * F x)
      (volume.restrict ProductModel.unitInterval) := (h₁.const_mul _).sub h₃
  have hh : (∫ x in ProductModel.unitInterval, F x - |x| ^ p * F x / w ^ p) ≤
      ∫ x in ProductModel.unitInterval, p * (Real.log w * F x - Real.log x * F x) := by
    refine integral_mono_ae (h₁.sub (h₂.div_const _)) (h₄.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with x hx
    have hi := mul_le_mul_of_nonneg_right (tangent_log hx hw p) (hf x).le
    rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_assoc, sub_mul] at hi
    exact hi
  rw [integral_sub h₁ (h₂.div_const _), integral_div, integral_const_mul,
    integral_sub (h₁.const_mul _) h₃, integral_const_mul] at hh
  simp only [centeredEvidence, latent_eq_log hc, direct, Pi.one_apply, one_mul]
  rw [div_le_iff₀ hp, div_right_comm]
  linarith only [hh]

theorem centered_bounds (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hw' : w ≤ 1) :
    (r * branchMoment r ρ 0 F - r * branchMoment r ρ p F / w ^ p) / p ≤
        centeredMoment r ρ w F ∧
    centeredMoment r ρ w F ≤ shortEvidence F w / F 0 := by
  have hh := multiplier_mem hc hf hr hρ
  constructor
  · rw [branch_zero, branch_eq, centeredMoment, mul_div_assoc, ← mul_sub, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (centered_lower hc hf hw hp) hh.1
  have he : centeredEvidence w F ≤ shortEvidence F w := by
    unfold centeredEvidence shortEvidence
    linarith only [evidence_split_upper hc (fun x => (hf x).le) hw hw']
  unfold centeredMoment
  refine (mul_le_mul_of_nonneg_left he hh.1).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hh.2)
    (shortEvidence_nonneg (fun x => (hf x).le) hw.le)

end Rati.SLT.DiscountProbe.Atom
