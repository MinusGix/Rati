/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EvenOrder
import RatiSLT.ProductLog
import RatiSLT.SignalMoment

/-! # Signal moment densities at arbitrary nonnegative prior odds

Integrating out the latent multiplier produces a logarithmic density
on the signed signal. Weighting by a power leaves the same logarithmic
factor in every signal report. Thus their ratios are strictly ordered.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {x y : ℝ}
open Atom

variable {p q r ρ : ℝ}

def signalDensity (ρ p x : ℝ) := |x| ^ p * (1 - ρ * Real.log x)

theorem density_even (ρ : ℝ) (hp : 0 ≤ p) : EvenWeight (signalDensity ρ p) := by
  have hc : Continuous (fun x : ℝ => |x| ^ p) :=
    (Real.continuous_rpow_const hp).comp continuous_abs
  have hi := log_mul_integrable hc
  refine ⟨?_, fun x => by rw [signalDensity, signalDensity, abs_neg, Real.log_neg_eq_log]⟩
  have he : signalDensity ρ p = fun x => |x| ^ p - ρ * (Real.log x * |x| ^ p) := by
    ext
    unfold signalDensity
    ring
  rw [he]
  exact hc.integrableOn_Icc.sub (hi.const_mul _)

theorem signal_density {F : ℝ → ℝ} (hc : Continuous F) (ρ : ℝ) (hp : 0 ≤ p) :
    signalNumerator ρ p F = direct F (signalDensity ρ p) := by
  have hi := continuous_signalTilt hp hc
  rw [signalNumerator, latent_eq_log hi]
  have he (x) : signalDensity ρ p x * F x =
      signalTilt p F x - ρ * (Real.log x * signalTilt p F x) := by
    unfold signalDensity signalTilt
    ring
  simp only [direct, he]
  rw [integral_sub hi.integrableOn_Icc ((log_mul_integrable hi).const_mul _), integral_const_mul]
  unfold signalTilt
  ring

theorem priorDensity_pos (hρ : 0 ≤ ρ) (hx : |x| ∈ Ioc (0 : ℝ) 1) :
    0 < 1 - ρ * Real.log x := by
  have hl : Real.log x ≤ 0 := by
    rw [← Real.log_abs]
    exact Real.log_nonpos hx.1.le hx.2
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hρ hl).trans_lt zero_lt_one)

theorem density_strict (hρ : 0 ≤ ρ) (hpq : p < q)
    (hx : |x| ∈ Ioc (0 : ℝ) 1) (hy : |y| ∈ Ioc (0 : ℝ) 1) (hxy : |x| < |y|) :
    signalDensity ρ q x * signalDensity ρ p y <
      signalDensity ρ p x * signalDensity ρ q y := by
  have he (z : ℝ) (hz : 0 < |z|) :
      signalDensity ρ q z = |z| ^ (q - p) * signalDensity ρ p z := by
    rw [signalDensity, signalDensity, ← mul_assoc, ← Real.rpow_add hz, sub_add_cancel]
  have h₁ := mul_pos (Real.rpow_pos_of_pos hx.1 p) (priorDensity_pos hρ hx)
  have h₂ := mul_pos (Real.rpow_pos_of_pos hy.1 p) (priorDensity_pos hρ hy)
  rw [he x hx.1, he y hy.1, mul_assoc, mul_left_comm (signalDensity ρ p x)]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hx.1.le hxy (sub_pos.mpr hpq)) (mul_pos h₁ h₂)

end Rati.SLT.DiscountProbe.Local
