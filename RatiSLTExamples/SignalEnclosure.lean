/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalVolumes

/-!
# Enclosing a statistical sublevel set by short conditional intervals
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Set Filter SectionVolume

def magnification (x : ℝ) := max 1 (1 / Real.sqrt (coefficient x))

def sublevel {U : Type*} (f : U → ℝ) (x b : ℝ) (n : ℕ) (R : ℝ) :=
  {w : U × ℝ | error x b n (f w.1,w.2) ≤ R * noise b n}

variable {x b y α R s : ℝ} {n : ℕ} {U : Type*} {f : U → ℝ}

theorem sublevel_measurable [MeasurableSpace U] (hf : Measurable f) (x b : ℝ) (n : ℕ)
    (R : ℝ) : MeasurableSet (sublevel f x b n R) :=
  measurableSet_le (measurable_error (hf.comp (measurable_fst (β := ℝ))) measurable_snd x b n)
    measurable_const

theorem mag_one (x : ℝ) : 1 ≤ magnification x := le_max_left _ _

theorem mag_pos (x : ℝ) : 0 < magnification x := zero_lt_one.trans_le (mag_one _)

namespace Valid

variable (h : Valid b n)
include h

theorem level_sub (hx : x ≠ 0) (hs : 1 ≤ s) :
    {w : U × ℝ | level x b n (f w.1,w.2) ≤ s} ⊆ sublevel f x b n (s * magnification x) := by
  intro w hw
  have hc := coefficient_pos hx
  have hi := h.ip
  have hn := h.noise_pos
  have hm := mag_pos x
  have hp := Real.sqrt_pos.mpr hc
  have hs' := zero_lt_one.trans_le hs
  refine le_trans (b := s * (1 / Real.sqrt (coefficient x)) * noise b n) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hs'.le) hn.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,div_pow,one_pow,Real.sq_sqrt hc.le,h.noise_sq]
  change coefficient x * info b n * error x b n (f w.1,w.2) ^ 2 ≤ s at hw
  field_simp
  nlinarith only [hw,hs]

theorem enclosed (hx : |x| ≤ 1) (hx' : x ≠ 0) (hr : 1 ≤ R)
    (hR : R * rewardWidth b n ≤ 1 / 2) (he : error x b n (y, α) ≤ R * noise b n) :
    α ∈ Icc (b - R * speedWidth b n) (b + R * speedWidth b n) ∧
    |y - center x b n α| ≤ 3 * R * noise b n := by
  have hp := zero_lt_one.trans_le hr
  have ht := (mul_le_mul_of_nonneg_left h.noise_reward hp.le).trans hR
  have hh : max |terminal x b n (y,α) - 1| |(b-α) * width b n| ≤ R * noise b n :=
    (min_le_iff.mp he).resolve_left (by linarith only [ht])
  obtain ⟨hz,hd⟩ := max_le_iff.mp hh
  rw [abs_mul, abs_of_pos h.wp, ← h.speed_mul, ← mul_assoc] at hd
  have hα := (le_of_mul_le_mul_right hd h.wp)
  have hu : α ∈ Icc (b - R * speedWidth b n) (b + R * speedWidth b n) := by
    obtain ⟨hl,hu⟩ := abs_le.mp hα
    exact ⟨by linarith,by linarith⟩
  refine ⟨hu,?_⟩
  let D := Real.log n * (b-α)
  have hD : |D| ≤ 1 / 2 := by
    rw [show D = Real.log n * (b-α) from rfl,abs_mul,abs_of_pos h.lp]
    refine (mul_le_mul_of_nonneg_left hα h.lp.le).trans ?_
    rwa [mul_left_comm, h.speed_log]
  have hE : Real.exp (-D) ≤ 3 := by
    have ha := Real.abs_exp_sub_one_le (x := -D) (by rw [abs_neg]; linarith)
    rw [abs_neg] at ha
    linarith only [ha,hD,le_abs_self (Real.exp (-D) - 1)]
  have hi : y - center x b n α = x * (terminal x b n (y,α) - 1) * Real.exp (-D) := by
    rw [mul_sub,terminal,mul_div_cancel₀ _ hx',sub_mul,center]
    change y - x * Real.exp (-D) = y * Real.exp D * Real.exp (-D) - x * 1 * Real.exp (-D)
    rw [mul_assoc y,← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  rw [hi,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hz) hE
    (Real.exp_pos _).le (mul_nonneg hp.le h.noise_pos.le)).trans_eq ?_
  ring

theorem center_close (hx : |x| ≤ 1) (hr : 1 ≤ R) (hR : R * rewardWidth b n ≤ 1 / 2)
    (hα : α ∈ Icc (b - R * speedWidth b n) (b + R * speedWidth b n)) :
    |center x b n α - x| + 3 * R * noise b n ≤ 5 * R * rewardWidth b n := by
  have he : |-(Real.log n * (b-α))| ≤ R * rewardWidth b n := by
    rw [abs_neg,abs_mul,abs_of_pos h.lp,← h.speed_log,mul_left_comm R]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hα.2],by linarith [hα.1]⟩) h.lp.le
  have ht := Real.abs_exp_sub_one_le (he.trans (hR.trans (by norm_num)))
  rw [center,← mul_sub_one,abs_mul]
  have hh := (mul_le_of_le_one_left (abs_nonneg _) hx).trans ht
  linarith only [hh,he,mul_le_mul_of_nonneg_left h.noise_reward (zero_le_one.trans hr)]

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
