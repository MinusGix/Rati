/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityAdaptiveTangent

/-!
# A global upper line on the two-guess branch

The entropy difference is concave on the full interval.
The clipped cross entropy lies below the line obtained
by freezing the model at the point of tangency.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Fitted Distortion

variable {c p u : ℝ}

def gap (c u : ℝ) := binEntropy u - binEntropy (c*u)
def gapSlope (c u : ℝ) := logOdds u - c*logOdds (c*u)
def twoSlope (c u : ℝ) := logOdds u + 2*gapSlope c u

theorem scaled (hc : c ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    c*u ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hc.1 hu.1,(mul_le_of_le_one_left hu.1.le hc.2).trans_lt hu.2⟩

theorem gap_deriv (hc : c ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (gap c) (gapSlope c u) u := by
  have d := (entropy_deriv (scaled hc hu)).comp u ((hasDerivAt_id' u).const_mul c)
  refine ((entropy_deriv hu).sub d).congr_deriv ?_
  unfold gapSlope
  ring

theorem gap_second (hc : c ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ v, HasDerivAt (gapSlope c) v u ∧ v ≤ 0 := by
  have h := scaled hc hu
  have d := (odds_deriv h).comp u ((hasDerivAt_id' u).const_mul c)
  refine ⟨(c-1)/(u*(1-u)*(1-c*u)),((odds_deriv hu).sub (d.const_mul c)).congr_deriv ?_,
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc.2) (mul_nonneg
      (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) (sub_nonneg.mpr h.2.le))⟩
  have cp := hc.1
  have z := hu.1
  have a := sub_pos.mpr hu.2
  have b := sub_pos.mpr h.2
  rw [mul_comm c u] at b
  field_simp
  ring

theorem two_support (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (hp : p ∈ Ioc (0 : ℝ) (1 / 2))
    (hu : u ∈ Icc (0 : ℝ) 1) :
    adjusted (two c) u ≤ adjusted (two c) p + (u-p)*twoSlope c p := by
  have hs : c ∈ Ioc (0 : ℝ) 1 := ⟨by linarith only [hc.1],hc.2⟩
  have h : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1,by linarith only [hp.2]⟩
  have b := upper_line (f:=gap c) (by unfold gap; fun_prop)
    (fun _ => gap_deriv hs) (fun _ => gap_second hs)
    (Ioo_subset_Icc_self h) (gap_deriv hs h) hu
  have a := cap_best_at hp hu
  rw [adjusted,adjusted,two_eq hp.2,← self_entropy p,two,Fitted.price,twoSlope]
  unfold gap gapSlope logOdds binEntropy crossEntropy at *
  simp only [log_inv] at b ⊢
  linarith only [a,b]

end Rati.Condensation.NoisyParity.Words.Adaptive
