/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockLink

/-!
# The hardest block source and the tribonacci constant
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

/-- Replace the agreement flip by twice its complement. This runs
backwards from two to one as the crossover rises. -/
def tilt (p : ℝ) := 2 * (1 - agreementFlip p)

def factor (z : ℝ) := (2-z)*z^3

variable {p : ℝ}

theorem flip_mem (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    agreementFlip p ∈ Ioo (0 : ℝ) (1 / 2) := by
  have a : 0 < 2*(1-p) := by linarith only [hp.2]
  exact ⟨div_pos hp.1 a,(div_lt_iff₀ a).mpr (by linarith only [hp.2])⟩

theorem tilt_mem (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    tilt p ∈ Ioo (1 : ℝ) 2 := by
  obtain ⟨a,b⟩ := flip_mem hp
  unfold tilt
  constructor <;> linarith

theorem tilt_strict : StrictAntiOn tilt (Ioo (0 : ℝ) (1 / 2)) := by
  intro x hx y hy h
  have d : agreementFlip x < agreementFlip y := by
    rw [agreementFlip,agreementFlip,div_lt_div_iff₀ (by linarith only [hx.2])
      (by linarith only [hy.2])]
    linarith only [h]
  unfold tilt
  linarith

private theorem log_factor (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    log (factor (tilt p)) = 4 * log 2 + log (agreementFlip p) + 3 * log (1-agreementFlip p) := by
  have a := (flip_mem hp).1
  have b : 0 < 1-agreementFlip p := by linarith only [(flip_mem hp).2]
  rw [factor,tilt,show 2-2*(1-agreementFlip p) = 2*agreementFlip p by ring,
    log_mul (by positivity) (by positivity),log_pow,log_mul two_ne_zero a.ne',
    log_mul two_ne_zero b.ne']
  ring

private theorem log_flip (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    log (agreementFlip p) = log p - (log 2 + log (1-p)) := by
  have a : 0 < 1-p := by linarith only [hp.2]
  rw [agreementFlip,log_div hp.1.ne' (by positivity),log_mul two_ne_zero a.ne']

/-- The rate in terms of its slope, without binary entropies. -/
theorem rate_factor (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    binaryRate p = log ((1-agreementFlip p)/(1-p)) - p/2 * log (factor (tilt p)) := by
  have a : 0 < 1-p := by linarith only [hp.2]
  have b : 0 < 1-agreementFlip p := by linarith only [(flip_mem hp).2]
  rw [log_div b.ne' a.ne',log_factor hp,binaryRate,binEntropy,binEntropy]
  simp only [log_inv,log_flip hp]
  unfold agreementFlip
  field_simp
  ring

theorem rate_deriv (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt binaryRate (-(log (factor (tilt p)))/2) p := by
  have a : 0 < 1-p := by linarith only [hp.2]
  have h : HasDerivAt agreementFlip (1/(2*(1-p)^2)) p := by
    have f := (hasDerivAt_id' p).div (((hasDerivAt_id' p).const_sub 1).const_mul 2)
      (by dsimp; positivity)
    convert f using 1
    · rfl
    field_simp
    ring
  have b := (hasDerivAt_binEntropy (flip_mem hp).1.ne'
    (by linarith only [(flip_mem hp).2])).comp p h
  have d := (hasDerivAt_binEntropy hp.1.ne' (by linarith only [hp.2])).sub
    ((((hasDerivAt_id' p).const_sub 1).mul b).add ((hasDerivAt_id' p).mul_const (log 2)))
  convert d using 1
  · rfl
  dsimp only [Function.comp_apply]
  rw [log_factor hp,binEntropy]
  simp only [log_inv,log_flip hp]
  unfold agreementFlip
  field_simp
  ring

def cubic (z : ℝ) := z^3 - z^2 - z - 1

theorem cubic_strict : StrictMonoOn cubic (Ioi (1 : ℝ)) := by
  intro x hx y hy h
  have a : 1 < x := hx
  have b : 1 < y := hy
  have pos : 0 < x^2 + x*y + y^2 - x - y - 1 := by
    nlinarith only [a,b,mul_pos (sub_pos.mpr a) (sub_pos.mpr b),sq_nonneg (x-1),sq_nonneg (y-1)]
  unfold cubic
  linarith only [mul_pos (sub_pos.mpr h) pos]

private theorem root_exists :
    ∃ z ∈ Ioo (1.83928675521416113255 : ℝ) 1.83928675521416113256, cubic z = 0 :=
  intermediate_value_Ioo (by norm_num) (show ContinuousOn cubic _ by unfold cubic; fun_prop)
    (show (0 : ℝ) ∈ Ioo (cubic 1.83928675521416113255) (cubic 1.83928675521416113256)
      by norm_num [cubic])

/-- The unique root of z³ = z² + z + 1 above one. -/
def tribonacci := root_exists.choose

theorem root_eq : cubic tribonacci = 0 := root_exists.choose_spec.2

theorem root_mem : tribonacci ∈ Ioo (1.83928675521416113255 : ℝ) 1.83928675521416113256 :=
  root_exists.choose_spec.1

theorem root_gt : 1 < tribonacci := by linarith only [root_mem.1]

theorem factor_sub (z : ℝ) : factor z - 1 = -(z-1)*cubic z := by
  unfold factor cubic
  ring

theorem root_factor : (2-tribonacci)*tribonacci^3 = 1 := by
  have h := factor_sub tribonacci
  rw [root_eq,mul_zero] at h
  exact sub_eq_zero.mp h

/-- The crossover maximizing the asymptotic excess. -/
def peakNoise : Noise where
  p := 1 / (1 + tribonacci^3)
  pos := by have := root_gt; positivity
  small := by
    have h := pow_lt_pow_left₀ root_gt zero_le_one (by decide : 3 ≠ 0)
    rw [one_pow] at h
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

theorem peak_bounds :
    peakNoise.p ∈ Ioo (0.13846076583324573148 : ℝ) 0.13846076583324573149 := by
  have a := root_gt
  have b := pow_lt_pow_left₀ root_mem.1 (by norm_num) (by decide : 3 ≠ 0)
  have c := pow_lt_pow_left₀ root_mem.2 (by linarith) (by decide : 3 ≠ 0)
  exact ⟨(lt_div_iff₀ (by positivity : 0 < 1 + tribonacci^3)).mpr (by linarith only [c]),
    (div_lt_iff₀ (by positivity : 0 < 1 + tribonacci^3)).mpr (by linarith only [b])⟩

theorem peak_before_star : peakNoise.p < Priority.star.p :=
  peak_bounds.2.trans ((show (0.13846076583324573149 : ℝ) <
    (Priority.pLo : ℝ) by norm_num [Priority.pLo]).trans Priority.star.noise.1)

theorem tilt_peak : tilt peakNoise.p = tribonacci := by
  have a := root_gt
  have b : 0 < tribonacci := by linarith
  have h : peakNoise.p / (1 - peakNoise.p) = 2-tribonacci := by
    rw [div_eq_iff (by linarith only [peakNoise.small] : 1 - peakNoise.p ≠ 0)]
    change 1 / (1 + tribonacci^3) = (2-tribonacci)*(1-1/(1+tribonacci^3))
    field_simp
    linarith only [root_factor]
  unfold tilt agreementFlip
  have a : 0 < 1-peakNoise.p := by linarith only [peakNoise.small]
  rw [show peakNoise.p / (2*(1-peakNoise.p)) = peakNoise.p / (1-peakNoise.p) / 2 by field_simp,h]
  ring

theorem rate_rises : StrictMonoOn binaryRate (Ioc 0 peakNoise.p) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun x hx =>
    (rate_deriv ⟨hx.1,hx.2.trans_lt peakNoise.small⟩).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioc]
  intro p hp
  have h : p ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hp.1,hp.2.trans peakNoise.small⟩
  obtain ⟨a,b⟩ := tilt_mem h
  have lt := tilt_strict h ⟨peakNoise.pos,peakNoise.small⟩ hp.2
  rw [tilt_peak] at lt
  have c : cubic tribonacci < cubic (tilt p) := cubic_strict root_gt a lt
  rw [root_eq] at c
  rw [(rate_deriv h).deriv]
  apply half_pos
  apply neg_pos.mpr
  apply log_neg (mul_pos (sub_pos.mpr b) (pow_pos (zero_lt_one.trans a) 3))
  change factor (tilt p) < 1
  rw [← sub_neg,factor_sub]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr a)) c

theorem rate_falls : StrictAntiOn binaryRate (Ico peakNoise.p (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun x hx =>
    (rate_deriv ⟨peakNoise.pos.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt) ?_
  rw [interior_Ico]
  intro p hp
  have h : p ∈ Ioo (0 : ℝ) (1 / 2) := ⟨peakNoise.pos.trans hp.1,hp.2⟩
  have a := (tilt_mem h).1
  have lt := tilt_strict ⟨peakNoise.pos,peakNoise.small⟩ h hp.1
  rw [tilt_peak] at lt
  have c : cubic (tilt p) < cubic tribonacci := cubic_strict a root_gt lt
  rw [root_eq] at c
  rw [(rate_deriv h).deriv]
  apply div_neg_of_neg_of_pos _ zero_lt_two
  apply neg_neg_of_pos
  apply log_pos
  rw [← sub_pos,factor_sub]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr a)) c

theorem peak_value : binaryRate peakNoise.p = log (tribonacci * (3-tribonacci) / 2) := by
  have d := tilt_peak
  unfold tilt agreementFlip at d
  rw [rate_factor ⟨peakNoise.pos,peakNoise.small⟩,tilt_peak,
    show factor tribonacci = 1 from root_factor,log_one,mul_zero,sub_zero]
  congr 1
  have a : 0 < 1-peakNoise.p := by linarith only [peakNoise.small]
  unfold agreementFlip
  rw [← d]
  field_simp
  ring

/-- Both the sharp value and the unique equality case. -/
theorem peak (n : Noise) :
    binaryRate n.p ≤ log (tribonacci * (3-tribonacci) / 2) ∧
    (binaryRate n.p = log (tribonacci * (3-tribonacci) / 2) ↔ n.p = peakNoise.p) := by
  rw [← peak_value]
  rcases lt_trichotomy n.p peakNoise.p with l|e|g
  · have h := rate_rises ⟨n.pos,l.le⟩ ⟨peakNoise.pos,le_rfl⟩ l
    exact ⟨h.le,iff_of_false h.ne l.ne⟩
  · rw [e]
    simp
  have h := rate_falls ⟨le_rfl,peakNoise.small⟩ ⟨g.le,n.small⟩ g
  exact ⟨h.le,iff_of_false h.ne g.ne'⟩

end Rati.Condensation.NoisyParity.Words
