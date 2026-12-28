/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScaleIdentity
import RatiSLT.Decision

/-!
# Model probabilities as reward costs

Two models share a uniform reward x on [-1,1]. The direct model sees
x. The latent model sees xy for an independent uniform y. A common
continuous likelihood F is evaluated at that signal.

Give the latent model r times the prior mass of the direct model.
The posterior mean of |x|^r under the mixture is then exactly the
posterior probability of the direct model, for any positive real r.
-/

noncomputable section
namespace Rati.SLT.ProductModel

open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

abbrev unitInterval := Icc (-1 : ℝ) 1

variable {F : ℝ → ℝ} {r : ℝ}

private theorem power_deriv (r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => |t| ^ r) (r * |x| ^ r / x) x := by
  rcases hx.lt_or_gt with hx' | hx'
  · have hd := (hasDerivAt_id' x).neg.rpow_const (p := r)
      (Or.inl (by simpa using hx))
    rw [abs_of_neg hx', show r * (-x) ^ r / x = -1 * r * (-x) ^ (r-1) by
      rw [Real.rpow_sub_one (neg_ne_zero.mpr hx)]
      ring]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx'] with y hy
    rw [abs_of_neg hy]
    rfl
  · rw [abs_of_pos hx', mul_div_assoc, ← Real.rpow_sub_one hx]
    refine (Real.hasDerivAt_rpow_const (Or.inl hx)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx'] with y hy
    rw [abs_of_pos hy]

private def boundary (r : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  (1 - |x| ^ r) * primitive F x

private def difference (r : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  (1 - |x| ^ r) * (F x + F (-x)) - r * (|x| ^ r * slice F x)

private theorem boundary_deriv (hF : Continuous F) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (boundary r F) (difference r F x) x := by
  have hd := ((power_deriv r hx).const_sub 1).mul (primitive_deriv hF x)
  convert! hd using 1
  simp only [difference, primitive]
  field_simp
  ring

private theorem difference_zero (hr : 0 ≤ r) (hF : Continuous F) :
    (∫ x in unitInterval, difference r F x) = 0 := by
  have hp : Continuous (fun x : ℝ => |x| ^ r) :=
    (Real.continuous_rpow_const hr).comp continuous_abs
  have hb : Continuous (boundary r F) :=
    (continuous_const.sub hp).mul (continuous_id'.mul (continuous_slice hF))
  have hd : Continuous (difference r F) :=
    ((continuous_const.sub hp).mul (hF.add (hF.comp continuous_neg))).sub
      (continuous_const.mul (hp.mul (continuous_slice hF)))
  have h₁ : (∫ x in (-1 : ℝ)..0, difference r F x) =
      boundary r F 0 - boundary r F (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hb.continuousOn (fun _ hx => boundary_deriv hF hx.2.ne) (hd.intervalIntegrable _ _)
  have h₂ : (∫ x in (0 : ℝ)..1, difference r F x) =
      boundary r F 1 - boundary r F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hb.continuousOn (fun _ hx => boundary_deriv hF hx.1.ne') (hd.intervalIntegrable _ _)
  rw [unitInterval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hd.intervalIntegrable _ 0)
      (hd.intervalIntegrable _ _), h₁, h₂]
  simp [boundary, primitive]

/-- An unnormalized identity. The likelihood can even be signed. -/
theorem moment_complement (hr : 0 ≤ r) (hF : Continuous F) :
    r * (∫ x in unitInterval, |x| ^ r * slice F x) =
      2 * ((∫ x in unitInterval, F x) - ∫ x in unitInterval, |x| ^ r * F x) := by
  have hp : Continuous (fun x : ℝ => |x| ^ r) :=
    (Real.continuous_rpow_const hr).comp continuous_abs
  let H (x : ℝ) := (1 - |x| ^ r) * F x
  have hc : Continuous H := (continuous_const.sub hp).mul hF
  have he : (∫ x in unitInterval, H (-x)) = ∫ x in unitInterval, H x := by
    rw [unitInterval, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_neg, neg_neg]
  have he' : (∫ x in unitInterval, H x) =
      (∫ x in unitInterval, F x) - ∫ x in unitInterval, |x| ^ r * F x := by
    simp only [H, sub_mul, one_mul]
    exact integral_sub hF.integrableOn_Icc (hp.mul hF).integrableOn_Icc
  have hd : difference r F = fun x => H x + H (-x) - r * (|x| ^ r * slice F x) := by
    ext x
    simp only [difference, H, abs_neg, mul_add]
  have h := difference_zero hr hF
  have hf : IntegrableOn (fun x => H (-x)) unitInterval :=
    (hc.comp continuous_neg).integrableOn_Icc
  have h₁ : IntegrableOn (fun x => H x + H (-x)) unitInterval :=
    hc.integrableOn_Icc.add hf
  have h₂ : IntegrableOn (fun x => |x| ^ r * slice F x) unitInterval :=
    (hp.mul (continuous_slice hF)).integrableOn_Icc
  rw [hd, integral_sub h₁ (h₂.const_mul _), integral_add hc.integrableOn_Icc hf,
    integral_const_mul, he, he'] at h
  linarith only [h]

/-- Integrals against the two normalized reward priors. -/
def direct (F g : ℝ → ℝ) := (∫ x in unitInterval, g x * F x) / 2

def latent (F g : ℝ → ℝ) := (∫ x in unitInterval, g x * slice F x) / 4

/-- Prior odds of 1 to ρ. The common factor 1/(1+ρ) cancels. -/
def mixture (ρ : ℝ) (F : ℝ → ℝ) (g : Bool → ℝ → ℝ) :=
  direct F (g true) + ρ * latent F (g false)

def posterior (ρ : ℝ) (F : ℝ → ℝ) (g : Bool → ℝ → ℝ) :=
  mixture ρ F g / mixture ρ F 1

def directProb (ρ : ℝ) (F : ℝ → ℝ) :=
  posterior ρ F (fun d _ => if d then 1 else 0)

def rewardCost (ρ r : ℝ) (F : ℝ → ℝ) :=
  posterior ρ F (fun _ x => |x| ^ r)

theorem directProb_eq (ρ : ℝ) (F : ℝ → ℝ) :
    directProb ρ F = direct F 1 / (direct F 1 + ρ * latent F 1) := by
  simp [directProb, posterior, mixture, direct, latent]

theorem rewardCost_eq (ρ r : ℝ) (F : ℝ → ℝ) :
    rewardCost ρ r F = (direct F (fun x => |x| ^ r) + ρ * latent F (fun x => |x| ^ r)) /
      (direct F 1 + ρ * latent F 1) := rfl

theorem moment_identity (hr : 0 ≤ r) (hF : Continuous F) :
    direct F (fun x => |x| ^ r) + r * latent F (fun x => |x| ^ r) = direct F 1 := by
  simp only [direct, latent, Pi.one_apply, one_mul]
  linarith only [moment_complement hr hF]

theorem posterior_difference (ρ : ℝ) (hr : 0 ≤ r) (hF : Continuous F) :
    rewardCost ρ r F - directProb ρ F =
      (ρ - r) * latent F (fun x => |x| ^ r) / (direct F 1 + ρ * latent F 1) := by
  rw [rewardCost_eq, directProb_eq, ← sub_div, sub_mul, ← moment_identity hr hF]
  ring

/-- An exact identity for each record, including after integrating
out any common nuisance parameter inside F. -/
theorem matched (hr : 0 ≤ r) (hF : Continuous F) : rewardCost r r F = directProb r F := by
  rw [rewardCost_eq, directProb_eq, moment_identity hr hF]

theorem unit_integral_pos {g : ℝ → ℝ} (hg : Continuous g)
    (h₀ : ∀ x, 0 ≤ g x) (hp : ∀ x : ℝ, 0 < x → 0 < g x) :
    0 < ∫ x in unitInterval, g x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall h₀) hg.integrableOn_Icc]
  have hi : 0 < volume (Icc (1/2 : ℝ) 1) := by norm_num [Real.volume_Icc]
  refine hi.trans_le (measure_mono fun x hx => ⟨(hp x ?_).ne', ?_⟩)
  · exact (by norm_num : (0 : ℝ) < 1/2).trans_le hx.1
  · exact Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 1/2) le_rfl hx

theorem direct_pos (hF : Continuous F) (hf : ∀ x, 0 < F x) : 0 < direct F 1 := by
  simp only [direct, Pi.one_apply, one_mul]
  exact div_pos (unit_integral_pos hF (fun _ => (hf _).le) (fun _ _ => hf _)) (by norm_num)

theorem latent_power_pos (hr : 0 ≤ r) (hF : Continuous F) (hf : ∀ x, 0 < F x) :
    0 < latent F (fun x => |x| ^ r) := by
  have hs (x : ℝ) : 0 < slice F x :=
    unit_integral_pos (g := fun y => F (x*y)) (by fun_prop) (fun _ => (hf _).le) (fun _ _ => hf _)
  have hp := (Real.continuous_rpow_const hr).comp continuous_abs
  exact div_pos (unit_integral_pos (hp.mul (continuous_slice hF))
    (fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hs x).le)
    (fun x hx => mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _) (hs x))) (by norm_num)

theorem latent_pos (hF : Continuous F) (hf : ∀ x, 0 < F x) : 0 < latent F 1 := by
  simpa only [Real.rpow_zero, latent, Pi.one_apply] using latent_power_pos (le_refl 0) hF hf

variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hF : Continuous F) (hf : ∀ x, 0 < F x)

include hρ hr hF hf

theorem matched_iff : rewardCost ρ r F = directProb ρ F ↔ ρ = r := by
  have hd := direct_pos hF hf
  have hl := latent_pos hF hf
  have hp := latent_power_pos hr hF hf
  rw [← sub_eq_zero, posterior_difference ρ hr hF, div_eq_zero_iff,
    mul_eq_zero, sub_eq_zero, or_iff_left hp.ne', or_iff_left (by positivity)]

theorem rewardCost_lt_iff : rewardCost ρ r F < directProb ρ F ↔ ρ < r := by
  have hd := direct_pos hF hf
  have hl := latent_pos hF hf
  have hp := latent_power_pos hr hF hf
  rw [← sub_neg, posterior_difference ρ hr hF, div_lt_iff₀ (by positivity), zero_mul,
    ← zero_mul (latent F (fun x => |x| ^ r)), mul_lt_mul_iff_left₀ hp, sub_neg]

end Rati.SLT.ProductModel
