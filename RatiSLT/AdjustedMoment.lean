/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectVolume

/-! # An effective null weight for three-model reward moments

With prior weights r : 1 : ρ, multiply the posterior moment by r.
The result is a sum of two direct reports at adjusted odds
r / (1 + ρ K), where K is the latent to direct evidence ratio.
The deterministic bounds below use any upper or lower estimate of K.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology
open ProductModel ScaleIdentity

variable {r ρ v p : ℝ} {F : ℝ → ℝ}

/-- Expected absolute reward to the power p. The null contributes zero. -/
def fullMoment (r ρ p : ℝ) (F : ℝ → ℝ) :=
  mixture ρ F (fun _ x => |x| ^ p) / (r * F 0 + mixture ρ F 1)

theorem fullMoment_two (r ρ : ℝ) (F : ℝ → ℝ) :
    fullMoment r ρ 2 F = withNull r ρ F := by
  simp only [fullMoment, withNull, Real.rpow_two, sq_abs]

def scaledMoment (v p : ℝ) (F : ℝ → ℝ) := v * directMoment v p F

def blend (v ρ p : ℝ) (F : ℝ → ℝ) :=
  scaledMoment v p F + ρ / p * scaledMoment v 0 F

variable (hF : Continuous F) (hf : ∀ x, 0 < F x) (hρ : 0 ≤ ρ) (hp : 0 < p)

include hF hf hp in
theorem direct_power_pos : 0 < direct F (fun x => |x| ^ p) :=
  half_pos (unit_integral_pos (((Real.continuous_rpow_const hp.le).comp continuous_abs).mul hF)
    (fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (hf x).le)
    (fun x hx => mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _) (hf x)))

include hF hf hρ hp

theorem fullMoment_mem (hr : 0 ≤ r) : fullMoment r ρ p F ∈ Ioc (0 : ℝ) 1 := by
  have hd := direct_power_pos hF hf hp
  have hl := latent_power_pos hp.le hF hf
  have h₀ := hf 0
  have h₁ := direct_pos hF hf
  have h₂ := latent_pos hF hf
  have hu : direct F (fun x => |x| ^ p) ≤ direct F 1 := by
    linarith only [moment_identity hp.le hF, mul_pos hp hl]
  have hv : latent F (fun x => |x| ^ p) ≤ latent F 1 := by
    simp only [latent, Pi.one_apply, one_mul]
    have hc := continuous_slice hF
    have hi := ((Real.continuous_rpow_const hp.le).comp continuous_abs).mul hc
    refine div_le_div_of_nonneg_right
      (setIntegral_mono_on hi.integrableOn_Icc hc.integrableOn_Icc measurableSet_Icc ?_)
      (by norm_num)
    intro x hx
    have hs : 0 < slice F x := unit_integral_pos (g := fun y => F (x*y))
      (by fun_prop) (fun _ => (hf _).le) (fun _ _ => hf _)
    exact mul_le_of_le_one_left hs.le (Real.rpow_le_one (abs_nonneg x) (abs_le.mpr hx) hp.le)
  simp only [fullMoment, mixture, Pi.one_apply]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact (add_le_add hu (mul_le_mul_of_nonneg_left hv hρ)).trans
    (le_add_of_nonneg_left (mul_nonneg hr h₀.le))

omit hf hρ in
theorem blend_eq (v ρ : ℝ) :
    blend v ρ p F - ρ / p * scaledMoment v p F =
      v * mixture ρ F (fun _ x => |x| ^ p) / (v * F 0 + direct F 1) := by
  have he : direct F (fun x => |x| ^ p) + ρ / p * direct F 1 -
      ρ / p * direct F (fun x => |x| ^ p) = mixture ρ F (fun _ x => |x| ^ p) := by
    rw [mixture, ← moment_identity hp.le hF]
    field_simp
    ring
  rw [← he]
  simp only [blend, scaledMoment, directMoment, Real.rpow_zero, Pi.one_def]
  ring

theorem comparison (hr : 0 ≤ r) (hv : 0 ≤ v) :
    ∃ a > 0, r * fullMoment r ρ p F - (blend v ρ p F - ρ / p * scaledMoment v p F) =
      (r - v * (1 + ρ * factor F)) * a := by
  have hd := direct_pos hF hf
  have h₀ := hf 0
  have hm : 0 < mixture ρ F (fun _ x => |x| ^ p) :=
    add_pos_of_pos_of_nonneg (direct_power_pos hF hf hp)
      (mul_nonneg hρ (latent_power_pos hp.le hF hf).le)
  have hn : 0 < mixture ρ F 1 :=
    add_pos_of_pos_of_nonneg hd (mul_nonneg hρ (latent_pos hF hf).le)
  have he : (1 + ρ * factor F) * direct F 1 = mixture ρ F 1 := by
    rw [add_mul, one_mul, mul_assoc, factor, div_mul_cancel₀ _ hd.ne']
    rfl
  refine ⟨direct F 1 * mixture ρ F (fun _ x => |x| ^ p) /
    ((r * F 0 + mixture ρ F 1) * (v * F 0 + direct F 1)), by positivity, ?_⟩
  rw [blend_eq hF hp, fullMoment, ← he]
  have hq := factor_pos hF hf
  field_simp
  ring

theorem compare_lower (hr : 0 ≤ r) (hv : 0 ≤ v) (he : v * (1 + ρ * factor F) ≤ r) :
    blend v ρ p F - ρ / p * scaledMoment v p F ≤ r * fullMoment r ρ p F := by
  obtain ⟨a, ha, hh⟩ := comparison hF hf hρ hp hr hv
  exact sub_nonneg.mp (hh.symm ▸ mul_nonneg (sub_nonneg.mpr he) ha.le)

theorem compare_upper (hr : 0 ≤ r) (hv : 0 ≤ v) (he : r ≤ v * (1 + ρ * factor F)) :
    r * fullMoment r ρ p F ≤ blend v ρ p F := by
  obtain ⟨a, ha, hh⟩ := comparison hF hf hρ hp hr hv
  have h₀ := hf 0
  have hd := direct_pos hF hf
  have hn : 0 ≤ scaledMoment v p F :=
    mul_nonneg hv (div_nonneg (direct_power_pos hF hf hp).le (by positivity))
  exact (sub_nonpos.mp (hh.symm ▸ mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr he) ha.le)).trans (sub_le_self _ (mul_nonneg (div_nonneg hρ hp.le) hn))

end Rati.SLT.DiscountProbe.Atom
