/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuarticPrecision

/-! # Recovering squared raw scores from the posterior

A polynomial saving in the sum of fourth powers over the information
suffices to control errors after multiplying by B and any power of
log t. Bounded sums of fourth powers are one important example.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u v t r : ℝ}
  {g : ℝ → ℝ} {D : Design} {a : (n : ℕ) → Fin n → Bool} {q : ℝ}
open Observable ProductModel

/-- Q = o(t^q) for some q < 1, where Q is the sum of fourth powers. -/
def SublinearFourth (D : Design) :=
  ∃ q < (1 : ℝ), Tendsto (fun n => (1 + fourthStrength (D n)) / time (D n) ^ q)
    atTop (𝓝 0)

theorem SublinearFourth.of_bounded (ht : Tendsto (fun n => time (D n)) atTop atTop)
    (h : ∃ C, ∀ n, fourthStrength (D n) ≤ C) : SublinearFourth D := by
  obtain ⟨C, hc⟩ := h
  refine ⟨1 / 2, by norm_num, squeeze_zero (fun n => div_nonneg
    (add_nonneg zero_le_one (fourth_nonneg _)) (Real.rpow_nonneg (time_pos _).le _))
    (fun n => div_le_div_of_nonneg_right (add_le_add le_rfl (hc n))
      (Real.rpow_nonneg (time_pos _).le _)) ?_⟩
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht).const_div_atTop _

theorem SublinearFourth.transfer {E : ℕ → ℝ} (h : SublinearFourth D)
    (ht : Tendsto (fun n => time (D n)) atTop atTop)
    (he : ∀ r < (2 : ℝ), Tendsto
      (fun n => time (D n) ^ r / (1 + fourthStrength (D n)) * E n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => Real.log (time (D n)) ^ k * (strength (D n) * E n)) atTop (𝓝 0) := by
  obtain ⟨q, hq, hh⟩ := h
  obtain ⟨s, hs, hs'⟩ := exists_between (sub_pos.mpr hq)
  have hl := (isLittleO_log_rpow_rpow_atTop k hs).tendsto_div_nhds_zero.comp ht
  simp only [Function.comp_def, Real.rpow_natCast] at hl
  have hp := (hl.mul hh).mul (he (1 + s + q) (by linarith only [hs']))
  simp only [mul_zero] at hp
  have hu : Tendsto (fun n => Real.log (time (D n)) ^ k * (time (D n) * E n))
      atTop (𝓝 0) := by
    refine hp.congr fun n => ?_
    have ht' := time_pos (D n)
    have h₁ := fourth_nonneg (D n)
    rw [Real.rpow_add ht', Real.rpow_add ht', Real.rpow_one]
    field_simp
  have hh' := hu.abs
  rw [abs_zero] at hh'
  refine squeeze_zero_norm (fun n => ?_) hh'
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (strength_nonneg _), abs_of_pos (time_pos _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_two) (abs_nonneg _)) (abs_nonneg _)

namespace SublogScore
variable (h : SublogScore D a) (hq : SublinearFourth D)
include h hq

theorem exact_accuracy (hg : Observable g) (k : ℕ) :
    Tendsto (fun n => Real.log (time (D n)) ^ k * (strength (D n) *
      (exactReport (D n) (exactTilt (D n) (a n)) g -
        ∫ u, g u ∂gaussianReal (exactTilt (D n) (a n)) 1))) atTop (𝓝 0) :=
  hq.transfer h.grow (fun _ hr => h.precise hr hg) k

theorem exact_direct (k : ℕ) :
    Tendsto (fun n => Real.log (time (D n)) ^ k * (strength (D n) *
      (strength (D n) * directCost (likelihood (D n) (a n)) - 1) -
        score (D n) 0 (a n) ^ 2)) atTop (𝓝 0) := by
  refine (h.exact_accuracy hq Observable.square k).congr' ?_
  filter_upwards [h.strength_top.eventually (eventually_gt_atTop 0)] with n hn
  rw [exact_square hn, normal_second, exact_tilt_sq, sub_add_eq_sub_sub, mul_sub (strength _)
    (_ - 1), mul_div_cancel₀ _ hn.ne']

theorem exact_factor (k : ℕ) :
    Tendsto (fun n => Real.log (time (D n)) ^ k * (strength (D n) *
      (exactCorrection (D n) (a n) - logShift (exactTilt (D n) (a n))))) atTop (𝓝 0) := by
  have hh := (h.exact_accuracy hq log_observable k).const_mul 2
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [h.strength_top.eventually (eventually_gt_atTop 0)] with n hn
  rw [exact_log hn, logShift]
  ring

end SublogScore
end Rati.SLT.DiscountProbe.Local
