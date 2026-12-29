/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityAdaptivePair
import Rati.Condensation.ParityAdaptiveShared

/-!
# Crossing the switch costs no first-order error

At the switch the two agreement masses are squares. This
gives exact agreement of both the prices and their slopes.
Consequently a supporting line on one branch extends across
the entire other branch.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Distortion

variable {c u p : ℝ}

theorem meet (hc : c ∈ Ioc (1 / 2 : ℝ) 1) :
    adjusted (one c) (joinAt c) = adjusted (two c) (joinAt c) ∧
    oneSlope c (joinAt c) = twoSlope c (joinAt c) := by
  let b := joinAt c
  have hb : b ∈ Ioc (0 : ℝ) (1 / 2) := join_mem hc
  have eq : 2*(c*b)*(1-c*b) = b := by
    apply sub_eq_zero.mp
    rw [mix_eq hc]
    simp [b]
  have l : log ((c-1/2)*b) = 2*log (c*b) := by
    rw [show (c-1/2)*b = (c*b)^2 by linarith only [eq],log_pow]
    norm_num
  have r : log (1-(c+1/2)*b) = 2*log (1-c*b) := by
    rw [show 1-(c+1/2)*b = (1-c*b)^2 by linarith only [eq],log_pow]
    norm_num
  have pos := mul_pos (show 0 < c by linarith only [hc.1]) hb.1
  have h : 0 < 1-c*b := by linarith only [mul_le_of_le_one_left hb.1.le hc.2,hb.2]
  have z : log b = log 2 + log (c*b) + log (1-c*b) := by
    refine (congrArg log eq.symm).trans ?_
    rw [log_mul (by positivity) h.ne',log_mul two_ne_zero pos.ne']
  change adjusted (one c) b = adjusted (two c) b ∧ oneSlope c b = twoSlope c b
  constructor
  · rw [adjusted,adjusted,expand c hb.2,two_eq hb.2,expanded]
    simp only [negMulLog,binEntropy,log_inv,l,r,z]
    ring
  simp only [oneSlope,twoSlope,gapSlope,logOdds,l,r,z]
  ring

private theorem across {b p u x y z d e : ℝ} (side : p < b ∧ b ≤ u ∨ u ≤ b ∧ b < p)
    (first : y ≤ x + (b - p) * d) (back : x ≤ y + (p - b) * e)
    (last : z ≤ y + (u - b) * e) : z ≤ x + (u - p) * d := by
  rcases side with ⟨hp,hu⟩|⟨hu,hp⟩
  · have h : e ≤ d := le_of_mul_le_mul_left (by linarith only [first,back]) (sub_pos.mpr hp)
    linarith only [first,last,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
  have h : d ≤ e := le_of_mul_le_mul_left (by linarith only [first,back]) (sub_pos.mpr hp)
  linarith only [first,last,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

def line (c p : ℝ) := if p ≤ joinAt c then oneSlope c p else twoSlope c p

theorem support (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (hp : p ∈ Ioc (0 : ℝ) (1 / 2))
    (hu : u ∈ Icc (0 : ℝ) 1) :
    adjusted (curve c) u ≤ adjusted (curve c) p + (u-p)*line c p := by
  have hb := join_mem hc
  obtain ⟨value,slope⟩ := meet hc
  have left {v : ℝ} (h : v ≤ joinAt c) : adjusted (curve c) v = adjusted (one c) v := by
    simp [adjusted,curve,h]
  have right {v : ℝ} (h : joinAt c < v) : adjusted (curve c) v = adjusted (two c) v := by
    simp [adjusted,curve,h.not_ge]
  have hbp : joinAt c ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le,by linarith only [hb.2]⟩
  have hpp : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le,by linarith only [hp.2]⟩
  rcases le_or_gt p (joinAt c) with a|a
  · rw [left a,line,ite_eq_left a]
    rcases le_or_gt u (joinAt c) with b|b
    · rw [left b]
      exact one_support hc hp ⟨hu.1,b.trans hb.2⟩
    rw [right b]
    have last := two_support hc hb hu
    rw [← value,← slope] at last
    rcases a.eq_or_lt with e|e
    · rwa [e]
    exact across (.inl ⟨e,b.le⟩) (one_support hc hp (Ioc_subset_Icc_self hb))
      (one_support hc hb (Ioc_subset_Icc_self hp)) last
  rw [right a,line,ite_eq_right a.not_ge]
  rcases le_or_gt u (joinAt c) with b|b
  · rw [left b]
    have last := one_support hc hb (show u ∈ Icc (0 : ℝ) (1 / 2) from ⟨hu.1,b.trans hb.2⟩)
    rw [value,slope] at last
    exact across (.inr ⟨b,a⟩) (two_support hc hp hbp) (two_support hc hb hpp) last
  rw [right b]
  exact two_support hc hp hu

end Rati.Condensation.NoisyParity.Words.Adaptive
