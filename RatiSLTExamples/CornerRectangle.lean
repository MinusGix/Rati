/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CornerGeometry

/-!
# A rectangle of alternatives near a one-sided speed boundary

Moving the signal inward by its noise scale and allowing a small
increase in speed keeps the squared predictor distance bounded.
The same signal interval also works with a known speed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open BinaryEvidence MeasureTheory Filter Set
open scoped Topology

variable {U : Type*} {x b z : ℝ} {n : ℕ} {f : U → ℝ}

def inward (x b : ℝ) (n : ℕ) := x * (1 - noise b n)

def insideSignal (f : U → ℝ) (x b : ℝ) (n : ℕ) :=
  signalBall f (inward x b n) (thickness x b n)

def faster (b : ℝ) (n : ℕ) :=
  Icc (b + cornerWidth b n) (b + 2 * cornerWidth b n)

def rectangle (f : U → ℝ) (x b : ℝ) (n : ℕ) :=
  insideSignal f x b n ×ˢ faster b n

theorem measurable_rectangle [MeasurableSpace U] (hf : Measurable f) (x b : ℝ) (n : ℕ) :
    MeasurableSet (rectangle f x b n) :=
  (measurableSet_le (hf.sub measurable_const).abs measurable_const).prod measurableSet_Icc

namespace Valid

variable (h : Valid b n)
include h

theorem inward_gap (x : ℝ) : |x| - |inward x b n| = |x| * noise b n := by
  rw [inward,abs_mul,abs_of_nonneg (sub_nonneg.mpr h.noise_small)]
  ring

theorem inward_bounds (hx : |x| ≤ 1) {u : U} (hu : u ∈ insideSignal f x b n) :
    |x|/2 * noise b n ≤ |x| - |f u| ∧ |f u - x| ≤ 2 * noise b n := by
  change |f u - inward x b n| ≤ thickness x b n at hu
  have hl := (abs_sub_abs_le_abs_sub _ _).trans hu
  have hm := mul_le_of_le_one_left h.noise_pos.le hx
  have hp := mul_nonneg (abs_nonneg x) h.noise_pos.le
  constructor
  · unfold thickness at hl
    linarith only [h.inward_gap x,hl,hp]
  refine (abs_sub_le (f u) (inward x b n) x).trans ?_
  have he : |inward x b n - x| = |x| * noise b n := by
    rw [show inward x b n - x = -(x * noise b n) by unfold inward; ring,
      abs_neg,abs_mul,abs_of_pos h.noise_pos]
  linarith only [hu,he,hm,h.thickness_small hx]

theorem rectangle_losses (hx : |x| ≤ 1) {u : U × ℝ} (hu : u ∈ rectangle f x b n) :
    (|x|/2)^2 * noise b n ^ 2 ≤ signalLoss (fun w => f w.1) x u ∧
    cornerWidth b n ^ 2 ≤ speedLoss Prod.snd b u := by
  have hl := (h.inward_bounds hx hu.1).1.trans (abs_sub_abs_le_abs_sub _ _)
  rw [abs_sub_comm] at hl
  constructor
  · rw [signalLoss,← mul_pow,← sq_abs (f u.1 - x)]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) h.noise_pos.le) hl 2
  rw [speedLoss]
  exact le_min (pow_le_one₀ h.corner_pos.le (h.corner_noise.trans h.noise_small))
    (pow_le_pow_left₀ h.corner_pos.le (by linarith only [hu.2.1]) 2)

theorem forward_distance (hx : |x| ≤ 1) {u : U × ℝ}
    (hz : |f u.1 - x| ≤ 2 * noise b n) (hl : b ≤ u.2)
    (hu : u.2 - b ≤ 2 * cornerWidth b n) :
    distanceSq (path x b) (curve f) n u ≤ 160 := by
  refine le_trans (b := endpointStrength b n * (4 * noise b n) ^ 2) ?_ ?_
  · unfold endpointStrength distanceSq strength
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    change (predictor n (f u.1,u.2) i - cumulative (decay b) n i * x) ^ 2 ≤ _
    rw [predictor_at b, ← mul_sub, mul_pow, Real.rpow_def_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    let L := Real.log (↑(i.val + 1) : ℝ)
    have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Nat.succ_pos i.val)
    have hL' : L ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast i.isLt)
    let a := Real.exp (L * (b - u.2))
    have ha : a ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr hl))
    have hp : 0 ≤ a := (Real.exp_pos _).le
    have hd : 1 - a ≤ 2 * noise b n := by
      have he := mul_le_mul hL' hu (sub_nonneg.mpr hl) h.lp.le
      have hh : L * (b - u.2) + 1 ≤ a := Real.add_one_le_exp _
      linarith only [he,hh,h.corner_log]
    change (a * f u.1 - x)^2 ≤ _
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (abs_sub_le (a * f u.1) (a*x) x).trans ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg hp,abs_sub_comm (a*x),← one_sub_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith only [mul_le_of_le_one_left (abs_nonneg (f u.1-x)) ha,
      mul_le_of_le_one_right (sub_nonneg.mpr ha) hx,hz,hd]
  refine (mul_le_mul_of_nonneg_right h.info_upper (sq_nonneg _)).trans_eq ?_
  rw [mul_pow,h.noise_sq]
  have := h.ip
  field_simp
  ring

theorem rectangle_distance (hx : |x| ≤ 1) {u : U × ℝ} (hu : u ∈ rectangle f x b n) :
    distanceSq (path x b) (curve f) n u ≤ 160 :=
  h.forward_distance hx (h.inward_bounds hx hu.1).2
    (by linarith only [hu.2.1,h.corner_pos]) (by linarith only [hu.2.2])

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
