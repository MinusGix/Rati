/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PowerGain

/-! # A balanced gain curve

When the unknown relative price is k, the two gains are weighted by
1/k and k. The saddle point equalizes their contributions while
maximizing gain at that price. The compact parameter m = k²/(1+k²)
also covers sequences of prices escaping either end.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {p m b z : ℝ}

def rootMix (m : ℝ) := Real.sqrt (m * (1 - m))

def guaranteedGain (p b : ℝ) :=
  2 * Real.sqrt (powerDeficit p b * Real.negMulLog b)

def gainBalance (p m : ℝ) :=
  let b := bestShare (gainCurve p m)
  (1 - m) * powerDeficit p b - m * Real.negMulLog b

theorem deficit_pos (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1) : 0 < powerDeficit p b :=
  sub_pos.mpr (Real.rpow_lt_self_of_lt_one hb.1 hb.2 (by linarith only [hp]))

theorem entropy_pos (hb : b ∈ Ioo (0 : ℝ) 1) : 0 < Real.negMulLog b := by
  rw [Real.negMulLog]
  have hh := Real.log_neg hb.1 hb.2
  nlinarith only [mul_neg_of_pos_of_neg hb.1 hh]

theorem rootMix_pos (hm : m ∈ Ioo (0 : ℝ) 1) : 0 < rootMix m :=
  Real.sqrt_pos.mpr (mul_pos hm.1 (sub_pos.mpr hm.2))

theorem rootMix_mem (hm : m ∈ Icc (0 : ℝ) 1) : rootMix m ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
    ((mul_le_of_le_one_right hm.1 (sub_le_self _ hm.1)).trans hm.2)⟩

theorem guaranteedGain_pos (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1) :
    0 < guaranteedGain p b :=
  mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos (deficit_pos hp hb) (entropy_pos hb)))

theorem gainBalance_continuous (hp : 0 < p) :
    ContinuousOn (gainBalance p) (Icc (0 : ℝ) 1) := by
  have hc := (gain_family hp).continuous_bestShare
  have hd := hc.sub (hc.rpow_const (fun _ _ => Or.inr (show 0 ≤ p + 1 by positivity)))
  exact ((continuousOn_const.sub continuousOn_id).mul hd).sub
    (continuousOn_id.mul (Real.continuous_negMulLog.comp_continuousOn hc))

theorem exists_balance (hp : 0 < p) :
    ∃ m ∈ Ioo (0 : ℝ) 1, gainBalance p m = 0 := by
  have hl : 0 < gainBalance p 0 := by
    simpa only [gainBalance, sub_zero, one_mul, zero_mul] using
      deficit_pos hp ((gain_family hp).bestShare_mem (left_mem_Icc.mpr zero_le_one))
  have hr : gainBalance p 1 < 0 := by
    simpa only [gainBalance, sub_self, zero_mul, one_mul, zero_sub, neg_lt_zero] using
      entropy_pos ((gain_family hp).bestShare_mem (right_mem_Icc.mpr zero_le_one))
  obtain ⟨m, hm, he⟩ := intermediate_value_Icc' zero_le_one (gainBalance_continuous hp)
    (show (0 : ℝ) ∈ Icc (gainBalance p 1) (gainBalance p 0) from ⟨hr.le, hl.le⟩)
  refine ⟨m, ⟨hm.1.lt_of_ne ?_, hm.2.lt_of_ne ?_⟩, he⟩
  · intro hh
    exact hl.ne (he.symm.trans (congrArg (gainBalance p) hh.symm))
  intro hh
  exact hr.ne ((congrArg (gainBalance p) hh.symm).trans he)

def balancedWeight (p : ℝ) := Classical.epsilon fun m =>
  m ∈ Ioo (0 : ℝ) 1 ∧ gainBalance p m = 0

def robustShare (p : ℝ) := bestShare (gainCurve p (balancedWeight p))

def leastGap (p : ℝ) := guaranteedGain p (robustShare p)

theorem balancedWeight_spec (hp : 0 < p) :
    balancedWeight p ∈ Ioo (0 : ℝ) 1 ∧ gainBalance p (balancedWeight p) = 0 :=
  Classical.epsilon_spec (exists_balance hp)

theorem robustShare_mem (hp : 0 < p) : robustShare p ∈ Ioo (0 : ℝ) 1 :=
  (gain_family hp).bestShare_mem (Ioo_subset_Icc_self (balancedWeight_spec hp).1)

theorem leastGap_pos (hp : 0 < p) : 0 < leastGap p :=
  guaranteedGain_pos hp (robustShare_mem hp)

theorem deficit_nonneg (hp : 0 < p) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ powerDeficit p b :=
  sub_nonneg.mpr (Real.rpow_le_self_of_le_one hb.1 hb.2 (by linarith only [hp]))

theorem gain_floor (hm : m ∈ Icc (0 : ℝ) 1) (p b : ℝ) :
    min (powerDeficit p b) (Real.negMulLog b) ≤ gainCurve p m b := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (powerDeficit p b) (Real.negMulLog b))
    (sub_nonneg.mpr hm.2)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (powerDeficit p b) (Real.negMulLog b)) hm.1
  unfold gainCurve
  linarith only [h₁, h₂]

theorem gain_square (hp : 0 < p) (hm : m ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    gainCurve p m b ^ 2 = (guaranteedGain p b * rootMix m) ^ 2 +
      ((1 - m) * powerDeficit p b - m * Real.negMulLog b) ^ 2 := by
  have h₁ := mul_nonneg (deficit_nonneg hp hb) (Real.negMulLog_nonneg hb.1 hb.2)
  have h₂ := mul_nonneg hm.1 (sub_nonneg.mpr hm.2)
  rw [gainCurve, guaranteedGain, rootMix, mul_pow, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  ring

theorem guarantee (hp : 0 < p) (hm : m ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    guaranteedGain p b * rootMix m ≤ gainCurve p m b := by
  have hh := (le_min (deficit_nonneg hp hb) (Real.negMulLog_nonneg hb.1 hb.2)).trans
    (gain_floor hm p b)
  have hl : 0 ≤ guaranteedGain p b := by unfold guaranteedGain; positivity
  rw [← sq_le_sq₀ (mul_nonneg hl (rootMix_mem hm).1) hh, gain_square hp hm hb]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem guarantee_eq_iff (hp : 0 < p) (hm : m ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    gainCurve p m b = guaranteedGain p b * rootMix m ↔
      (1 - m) * powerDeficit p b = m * Real.negMulLog b := by
  have hh := gain_square hp hm hb
  constructor
  · intro he
    rw [he] at hh
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hh]))
  intro he
  rw [he, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hh
  have hl : 0 ≤ guaranteedGain p b := by unfold guaranteedGain; positivity
  have h₁ := mul_nonneg hl (rootMix_mem hm).1
  have h₂ := guarantee hp hm hb
  exact le_antisymm ((sq_le_sq₀ (h₁.trans h₂) h₁).mp hh.le) h₂

end Rati.Learning
