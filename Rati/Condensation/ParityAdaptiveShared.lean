/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityAdaptiveTangent

/-!
# The entropy correction for the common guess

Expand the perspective of binary entropy in the masses of
agreements with a correct and an incorrect guess. The smaller
of the two vanishes at zero disagreement.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Distortion

variable {c p u : ℝ}

/-- Cost of the trial, expressed with unnormalized masses. -/
def expanded (c u : ℝ) :=
  (1-u)*log 2 - negMulLog ((c-1/2)*u) - negMulLog (1-(c+1/2)*u) + negMulLog (1-u)

theorem expand (c : ℝ) (hu : u ≤ 1 / 2) : one c u = expanded c u := by
  have l : (1-u)*turn c u = (c-1/2)*u :=
    mul_div_cancel₀ _ (by linarith only [hu] : 1-u ≠ 0)
  have r : (1-u)*(1-turn c u) = 1-(c+1/2)*u := by linarith only [l]
  have a := negMulLog_mul (1-u) (turn c u)
  have b := negMulLog_mul (1-u) (1-turn c u)
  rw [l] at a
  rw [r] at b
  rw [one,expanded,binEntropy_eq_negMulLog_add_negMulLog_one_sub,a,b]
  ring

def oneSlope (c u : ℝ) :=
  -log 2 + (c-1/2)*log ((c-1/2)*u) - (c+1/2)*log (1-(c+1/2)*u) +
    log (1-u) + 2*logOdds u

theorem correct (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    1 / 4 ≤ 1 - (c + 1/2)*u := by
  nlinarith only [hu.1,hu.2,hc.2]

theorem one_deriv (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    HasDerivAt (adjusted (expanded c)) (oneSlope c u) u := by
  have hm : 0 < (c-1/2)*u := mul_pos (sub_pos.mpr hc.1) hu.1
  have hi : 0 < 1-(c+1/2)*u := by linarith only [correct hc hu]
  have hv : 0 < 1-u := by linarith only [hu.2]
  have z := hasDerivAt_id' u
  have l := (hasDerivAt_negMulLog hm.ne').comp u (z.const_mul (c-1/2))
  have r := (hasDerivAt_negMulLog hi.ne').comp u ((z.const_mul (c+1/2)).const_sub 1)
  have a := (hasDerivAt_negMulLog hv.ne').comp u (z.const_sub 1)
  have b := entropy_deriv (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu.1,sub_pos.mp hv⟩)
  have k := (((z.const_sub 1).mul_const (log 2)).sub l).sub r
  refine ((k.add a).add (b.const_mul 2)).congr_deriv ?_
  unfold oneSlope
  ring

theorem one_second (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ v, HasDerivAt (oneSlope c) v u ∧ v ≤ 0 := by
  have hp := hu.1
  have h := sub_pos.mpr hc.1
  have hi : 0 < 1-(c+1/2)*u := by linarith only [correct hc hu]
  have hv : 0 < 1-u := by linarith only [hu.2]
  have z := hasDerivAt_id' u
  have l := ((z.const_mul (c-1/2)).log (mul_pos h hp).ne').const_mul (c-1/2)
  have r := (((z.const_mul (c+1/2)).const_sub 1).log hi.ne').const_mul (c+1/2)
  have a := (z.const_sub 1).log hv.ne'
  have b := odds_deriv (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu.1,sub_pos.mp hv⟩)
  have k := ((l.const_add (-log 2)).sub r).add a
  refine ⟨((c-1/2)/(1-(c+1/2)*u)-2)/(u*(1-u)),(k.add (b.const_mul 2)).congr_deriv ?_,?_⟩
  · generalize hd : c+1/2 = d at hi ⊢
    have hn : 0 < 1-u*d := by rwa [mul_comm]
    field_simp
    subst d
    ring
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_iff₀ hi).mpr (by linarith only [hc.2,correct hc hu])))
    (mul_pos hp hv).le

theorem one_support (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (hp : p ∈ Ioc (0 : ℝ) (1 / 2))
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    adjusted (one c) u ≤ adjusted (one c) p + (u-p)*oneSlope c p := by
  have k := upper_line (f:=adjusted (expanded c)) (by unfold adjusted expanded; fun_prop)
    (fun _ h => one_deriv hc (Ioo_subset_Ioc_self h))
    (fun _ h => one_second hc (Ioo_subset_Ioc_self h))
    (Ioc_subset_Icc_self hp) (one_deriv hc hp) hu
  simpa only [adjusted,expand c hu.2,expand c hp.2] using k

end Rati.Condensation.NoisyParity.Words.Adaptive
