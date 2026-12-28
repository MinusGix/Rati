/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalDensity

/-! # Reward moments as weights on the observable signal

On the direct branch the reward power is the signal power.
On the product branch its numerator contributes (1 - |u|^p) / p
per unit of signal prior. The ratio to non-null evidence is strictly
increasing in |u| for every nonnegative latent weight.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {x y : ℝ}
open Atom

variable {p q r ρ : ℝ}

def rewardDensity (ρ p x : ℝ) := |x| ^ p + ρ / p * (1 - |x| ^ p)

theorem reward_even (ρ : ℝ) (hp : 0 ≤ p) : EvenWeight (rewardDensity ρ p) := by
  have hc : Continuous (rewardDensity ρ p) := by
    unfold rewardDensity
    fun_prop (disch := exact Or.inr hp)
  exact ⟨hc.integrableOn_Icc, fun x => by rw [rewardDensity, rewardDensity, abs_neg]⟩

theorem reward_density {F : ℝ → ℝ} (hc : Continuous F) (ρ : ℝ) (hp : 0 < p) :
    mixture ρ F (fun _ x => |x| ^ p) = direct F (rewardDensity ρ p) := by
  have hi : Continuous (signalTilt p F) := continuous_signalTilt hp.le hc
  have he : mixture ρ F (fun _ x => |x| ^ p) =
      direct F (fun x => |x| ^ p) + ρ / p * (direct F 1 - direct F (fun x => |x| ^ p)) := by
    rw [mixture, ← moment_identity hp.le hc, add_sub_cancel_left, ← mul_assoc,
      div_mul_cancel₀ _ hp.ne']
  have hh (x : ℝ) : rewardDensity ρ p x * F x =
      signalTilt p F x + ρ / p * (F x - signalTilt p F x) := by
    unfold rewardDensity signalTilt
    ring
  rw [he]
  have hj : IntegrableOn (fun x => F x - signalTilt p F x) ProductModel.unitInterval :=
    hc.integrableOn_Icc.sub hi.integrableOn_Icc
  simp only [direct, hh, Pi.one_apply, one_mul]
  rw [integral_add hi.integrableOn_Icc (hj.const_mul _), integral_const_mul,
    integral_sub hc.integrableOn_Icc hi.integrableOn_Icc]
  unfold signalTilt
  ring

private theorem power_gap (p : ℝ) (hx : 0 < x) (hy : 0 < y) :
    y ^ p - x ^ p ≤ p * (Real.log y - Real.log x) * y ^ p := by
  have h₁ := Real.rpow_pos_of_pos hx p
  have h₂ := Real.rpow_pos_of_pos hy p
  have hh := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne', Real.log_rpow hx, Real.log_rpow hy,
    le_sub_iff_add_le, le_div_iff₀ h₂] at hh
  linarith only [hh]

private theorem reward_cross {X Y L M : ℝ} (hρ : 0 ≤ ρ) (hp : 0 < p) (hxy : X < Y)
    (hl : 0 ≤ L) (hm : L ≤ M) (hu : Y - X ≤ p * (M - L) * Y) (hv : p * L * Y ≤ 1 - Y) :
    (X + ρ / p * (1 - X)) * (1 + ρ * L) < (1 + ρ * M) * (Y + ρ / p * (1 - Y)) := by
  have h₁ : 0 ≤ p * L * (Y - X) + (p * (M - L) * Y - (Y - X)) :=
    add_nonneg (mul_nonneg (mul_nonneg hp.le hl) (sub_nonneg.mpr hxy.le)) (sub_nonneg.mpr hu)
  have h₂ : 0 ≤ (M - L) * (1 - Y) - L * (Y - X) := by
    linarith only [mul_le_mul_of_nonneg_left hu hl,
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hm)]
  field_simp
  linarith only [mul_pos hp (sub_pos.mpr hxy), mul_nonneg hρ h₁, mul_nonneg (sq_nonneg ρ) h₂]

theorem reward_density_strict (hρ : 0 ≤ ρ) (hp : 0 < p)
    (hx : |x| ∈ Ioc (0 : ℝ) 1) (hy : |y| ∈ Ioc (0 : ℝ) 1) (hxy : |x| < |y|) :
    rewardDensity ρ p x * signalDensity ρ 0 y <
      signalDensity ρ 0 x * rewardDensity ρ p y := by
  have hh := power_gap p zero_lt_one hy.1
  rw [Real.one_rpow, Real.log_one] at hh
  have hu := power_gap p hx.1 hy.1
  have hv := Real.log_le_log hx.1 hxy.le
  simp only [rewardDensity, signalDensity, Real.rpow_zero, one_mul]
  rw [← Real.log_abs x, ← Real.log_abs y, show 1 - ρ * Real.log |x| = 1 + ρ * -Real.log |x| by ring,
    show 1 - ρ * Real.log |y| = 1 + ρ * -Real.log |y| by ring]
  exact reward_cross hρ hp (Real.rpow_lt_rpow hx.1.le hxy hp)
    (neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2)) (neg_le_neg hv)
    (by simpa only [neg_sub_neg] using hu) (by linarith only [hh])

end Rati.SLT.DiscountProbe.Local
