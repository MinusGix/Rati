/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalVolumes

/-!
# Faster alternatives at an interior signal

The compensating signal grows for speeds just above b. Any fixed
room between the truth and the edge is enough to admit this strip.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter Set MeasureTheory BinaryEvidence SectionVolume
open scoped Topology

variable {U : Type*} {f : U → ℝ} {x y α b : ℝ} {n : ℕ}

def fasterSlice (b : ℝ) (n : ℕ) :=
  Icc (b + speedWidth b n) (b + 2 * speedWidth b n)

def fasterStrip (f : U → ℝ) (x b : ℝ) (n : ℕ) :=
  {w : U × ℝ | w.2 ∈ fasterSlice b n ∧ |f w.1 - center x b n w.2| ≤ thickness x b n}

theorem measurable_fasterStrip [MeasurableSpace U] (hf : Measurable f) (x b : ℝ) (n : ℕ) :
    MeasurableSet (fasterStrip f x b n) := by
  change MeasurableSet ((Prod.snd ⁻¹' fasterSlice b n) ∩
    {w : U × ℝ | |f w.1 - center x b n w.2| ≤ thickness x b n})
  exact (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (by unfold center; fun_prop) measurable_const)

theorem faster_gap (hα : α ∈ fasterSlice b n) :
    speedWidth b n ≤ α - b ∧ α - b ≤ 2 * speedWidth b n :=
  ⟨by linarith only [hα.1],by linarith only [hα.2]⟩

theorem center_out (x b α : ℝ) (n : ℕ) :
    |center x b n α| = |x| * Real.exp (Real.log n * (α-b)) := by
  rw [center,abs_mul,abs_of_pos (Real.exp_pos _),← mul_neg,neg_sub]

namespace Valid

variable (h : Valid b n)
include h

theorem faster_shift (hα : α ∈ fasterSlice b n) :
    rewardWidth b n ≤ Real.log n * (α-b) ∧
    Real.log n * (α-b) ≤ 2 * rewardWidth b n := by
  obtain ⟨hl,hu⟩ := faster_gap hα
  rw [← h.speed_log, mul_left_comm (2 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hl h.lp.le,mul_le_mul_of_nonneg_left hu h.lp.le⟩

theorem outward (hα : α ∈ fasterSlice b n) (x : ℝ) :
    |x| * rewardWidth b n ≤ |center x b n α| - |x| := by
  rw [center_out]
  have he := Real.add_one_le_exp (Real.log n * (α-b))
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg x),
    mul_le_mul_of_nonneg_left (h.faster_shift hα).1 (abs_nonneg x)]

theorem faster_losses {w : U × ℝ} (hw : w ∈ fasterStrip f x b n) :
    (|x|/4)^2 * rewardWidth b n ^ 2 ≤ signalLoss (fun z : U × ℝ => f z.1) x w ∧
    speedWidth b n ^ 2 ≤ speedLoss Prod.snd b w := by
  have he : |x| / 4 * rewardWidth b n ≤ |f w.1 - x| := by
    have ht := abs_sub_abs_le_abs_sub (center x b n w.2) (f w.1)
    rw [abs_sub_comm] at ht
    have hu := ht.trans hw.2
    unfold thickness at hu
    linarith only [hu,abs_sub_abs_le_abs_sub (f w.1) x,h.outward hw.1 x,
      mul_le_mul_of_nonneg_left h.noise_reward (abs_nonneg x),
      mul_nonneg (abs_nonneg x) h.reward_pos.le]
  constructor
  · rw [signalLoss,← mul_pow,← sq_abs (f w.1 - x)]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) h.reward_pos.le) he 2
  exact le_min (pow_le_one₀ h.speed_pos.le (h.speed_noise.trans h.noise_small))
    (pow_le_pow_left₀ h.speed_pos.le (faster_gap hw.1).1 2)

end Valid

theorem center_inside (hg : |x| < |y|) (hb : b ∈ Icc 0 (1 / 2)) :
    ∀ᶠ n in atTop, ∀ α ∈ fasterSlice b n, |center x b n α| ≤ |y| := by
  have hh : Tendsto (fun n => |x| * Real.exp (2 * rewardWidth b n)) atTop (𝓝 |x|) := by
    simpa using (((rewardWidth_zero hb).const_mul 2).rexp.const_mul |x|)
  filter_upwards [eventually_valid hb,hh.eventually (gt_mem_nhds hg)] with n h hn α hα
  rw [center_out]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h.faster_shift hα).2)
    (abs_nonneg _)).trans (le_of_lt hn)

variable [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {ν : Measure ℝ} [IsFiniteMeasure ν] {q : ℕ} {M : ℝ → ℝ}

theorem faster_volume (hf : SignalMass μ f y 0) (hν : FasterMass ν b q M)
    (hg : |x| < |y|) (hy : |y| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2)) :
    ∃ a > (0 : ℝ), ∀ᶠ n in atTop,
      a * stripScale b 0 M n ≤ (μ.prod ν).real (fasterStrip f x b n) := by
  obtain ⟨c,hc,hl⟩ := hf.lower
  obtain ⟨d,hd,hm⟩ := hν.lower
  have hp := abs_pos.mpr hx'
  refine ⟨c * (|x| / 4) * d,by positivity,?_⟩
  filter_upwards [eventually_valid hb, (speedWidth_zero hb).eventually hm,
    center_inside hg hb] with n h hn he
  have ht := h.thickness_pos hx'
  have hl' := mul_pos hc ht
  have hs : c * thickness x b n * ν.real (fasterSlice b n) ≤
      (μ.prod ν).real (fasterStrip f x b n) := by
    refine SectionVolume.lower (measurable_fasterStrip hf.measurable _ _ _)
      measurableSet_Icc hl'.le ?_
    intro α hα
    have hh := hl _ (he α hα) _ ⟨ht,(h.thickness_small (hg.le.trans hy)).trans h.noise_small⟩
    rw [pow_zero,mul_one] at hh
    exact hh.trans (measureReal_mono fun _ hw => ⟨hα,hw⟩)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hn hl'.le).trans hs)
  unfold thickness stripScale
  ring

end Rati.SLT.DiscountProbe.Ages.SpeedBand
