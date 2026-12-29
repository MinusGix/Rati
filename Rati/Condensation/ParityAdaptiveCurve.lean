/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedAllowance
import Rati.Condensation.ParityDistortionSplit

/-!
# The boundary when the error is proportional to the noise

At error c·u the price changes branch at u = (c - 1/2)/c².
This file treats the range 1/2 < c ≤ 1, including a switch
at the endpoint 1/2 when c = 1.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Fitted Distortion

variable {c u : ℝ}

def joinAt (c : ℝ) := (c - 1/2) / c^2
def turn (c u : ℝ) := (c - 1/2)*u / (1-u)
def one (c u : ℝ) := (1-u)*(log 2 - binEntropy (turn c u))
def two (c u : ℝ) := Fitted.price u (c*u)

/-- Rate charged on each empirical frequency, including 0 and 1. -/
def curve (c u : ℝ) := if u ≤ joinAt c then one c u else two c u

theorem join_mem (hc : c ∈ Ioc (1 / 2 : ℝ) 1) : joinAt c ∈ Ioc (0 : ℝ) (1 / 2) := by
  have cp : 0 < c := by linarith only [hc.1]
  exact ⟨div_pos (sub_pos.mpr hc.1) (pow_pos cp 2),
    (div_le_iff₀ (pow_pos cp 2)).mpr (by linarith only [sq_nonneg (1-c)])⟩

theorem join_mul (hc : c ∈ Ioc (1 / 2 : ℝ) 1) : c^2 * joinAt c = c - 1/2 :=
  mul_div_cancel₀ _ (pow_pos (by linarith only [hc.1] : 0 < c) 2).ne'

theorem mix_eq (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (u : ℝ) :
    2 * (c*u) * (1-c*u) - u = 2*u*(c^2*(joinAt c - u)) := by
  rw [mul_sub (c^2),join_mul hc]
  ring

theorem turn_mem (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    turn c u ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < 1-u := by linarith only [hu.2]
  exact ⟨div_pos (mul_pos (sub_pos.mpr hc.1) hu.1) h,
    (div_lt_one h).mpr (by nlinarith only [hu.1,hu.2,hc.2])⟩

theorem self_entropy (u : ℝ) : crossEntropy u u = binEntropy u := by
  rw [crossEntropy,binEntropy,log_inv,log_inv]
  ring

theorem two_eq (hu : u ≤ 1 / 2) (c : ℝ) :
    two c u = log 2 + binEntropy u - 2 * binEntropy (c * u) := by
  rw [two,Fitted.price,cap,min_eq_left hu,self_entropy]

theorem at_noise (x : Noise) (hc : c ∈ Ioc (1 / 2 : ℝ) 1) :
    curve c x.p = log 2 + Distortion.cost x.p (c*x.p) - binEntropy (c*x.p) := by
  have h : c*x.p ≤ x.p := mul_le_of_le_one_left x.pos.le hc.2
  rw [curve]
  split
  next a =>
    have mix : x.p ≤ 2 * (c*x.p) * (1-c*x.p) := by
      apply sub_nonneg.mp
      rw [mix_eq hc]
      exact mul_nonneg (mul_nonneg (by norm_num) x.pos.le)
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr a))
    have weak : splitPoint x.p ≤ c*x.p := by
      by_contra! l
      have k : 0 < 1 - splitPoint x.p - c*x.p := by linarith only [l,(split_mem x).2,x.small]
      linarith only [mix,split_eq x,mul_pos k (sub_pos.mpr l)]
    rw [high_cost x ⟨weak,h⟩,shared,Distortion.flip,one,turn,
      show c*x.p - x.p/2 = (c-1/2)*x.p by ring]
    ring
  next a =>
    have mix : 2 * (c*x.p) * (1-c*x.p) ≤ x.p := by
      apply sub_nonpos.mp
      rw [mix_eq hc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) x.pos.le)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (not_le.mp a).le))
    rw [two_eq x.small.le,cost_product x h mix]
    ring

end Rati.Condensation.NoisyParity.Words.Adaptive
