/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Rati.Learning.GainFamily
import Rati.Learning.PowerEntropy
import Rati.Learning.LorenzTV

/-! # From a power deficit to the entropy term

The maximizer is an optimal retained share. It moves continuously
between the pure power optimum and 1/e.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {p m b : ℝ}

def gainCurve (p m b : ℝ) :=
  (1 - m) * powerDeficit p b + m * Real.negMulLog b

theorem gainCurve_zero (p b : ℝ) : gainCurve p 0 b = powerDeficit p b := by
  simp [gainCurve]

theorem gainCurve_one (p b : ℝ) : gainCurve p 1 b = Real.negMulLog b := by
  simp [gainCurve]

theorem gain_family (hp : 0 < p) : GainFamily (gainCurve p) := by
  have hk : 1 < p + 1 := by linarith only [hp]
  have h₀ := zero_lt_one.trans hk
  constructor
  · unfold gainCurve powerDeficit
    fun_prop (disch := exact Or.inr h₀.le)
  · intro m hm
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hx' : x ∈ Ici (0 : ℝ) := hx.1
    have hy' : y ∈ Ici (0 : ℝ) := hy.1
    have h₁ := (strictConvexOn_rpow hk).2 hx' hy' hxy ha hb hab
    have h₂ := Real.strictConcaveOn_negMulLog.2 hx' hy' hxy ha hb hab
    simp only [smul_eq_mul] at h₁ h₂ ⊢
    have h₃ : a * powerDeficit p x + b * powerDeficit p y <
        powerDeficit p (a * x + b * y) := by
      unfold powerDeficit
      linarith only [h₁]
    rcases hm.1.eq_or_lt with he | hi
    · simpa only [← he, gainCurve_zero] using h₃
    unfold gainCurve
    linarith only [mul_le_mul_of_nonneg_left h₃.le (sub_nonneg.mpr hm.2),
      mul_lt_mul_of_pos_left h₂ hi]
  · intro m _
    simp [gainCurve, powerDeficit, Real.zero_rpow h₀.ne']
  intro m _
  simp [gainCurve, powerDeficit]

theorem best_power (hp : 0 < p) :
    bestShare (gainCurve p 0) = separatingShare (p + 1) := by
  have hk : 1 < p + 1 := by linarith only [hp]
  apply (gain_family hp).best_eq (left_mem_Icc.mpr zero_le_one)
    (Ioo_subset_Icc_self (separatingShare_mem hk))
  intro b hb
  change gainCurve p 0 b ≤ gainCurve p 0 _
  rw [gainCurve_zero, gainCurve_zero]
  exact powerTV_max hk hb.1

theorem best_entropy (hp : 0 < p) :
    bestShare (gainCurve p 1) = Real.exp (-1) := by
  have hb : Real.exp (-1) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
  apply (gain_family hp).best_eq (right_mem_Icc.mpr zero_le_one) hb
  intro b hi
  change gainCurve p 1 b ≤ gainCurve p 1 _
  rw [gainCurve_one, gainCurve_one, entropy_peak]
  exact entropy_max hi.1

theorem bestGain_power (hp : 0 < p) :
    bestGain (gainCurve p 0) = powerTV (p + 1) := by
  rw [bestGain, best_power hp, gainCurve_zero]
  rfl

theorem bestGain_entropy (hp : 0 < p) :
    bestGain (gainCurve p 1) = Real.exp (-1) := by
  rw [bestGain, best_entropy hp, gainCurve_one, entropy_peak]

def gainSlope (p m b : ℝ) :=
  (1 - m) * (1 - (p + 1) * b ^ p) + m * (-Real.log b - 1)

theorem gainCurve_deriv (p m : ℝ) (hb : 0 < b) :
    HasDerivAt (gainCurve p m) (gainSlope p m b) b := by
  have hh := (hasDerivAt_id' b).sub (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hb.ne'))
  rw [add_sub_cancel_right] at hh
  exact (hh.const_mul (1 - m)).add ((Real.hasDerivAt_negMulLog hb.ne').const_mul m)

theorem gainSlope_anti (hp : 0 < p) (hm : m ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (gainSlope p m) (Ioi (0 : ℝ)) := by
  intro x hx y _ hxy
  have h₁ := sub_lt_sub_left (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (le_of_lt hx) hxy hp) (show 0 < p + 1 by positivity)) 1
  have h₂ := sub_lt_sub_left (Real.log_lt_log hx hxy) (-1)
  rcases hm.1.eq_or_lt with he | hi
  · simpa only [gainSlope, ← he, sub_zero, one_mul, zero_mul, add_zero] using h₁
  unfold gainSlope
  linarith only [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hm.2),
    mul_lt_mul_of_pos_left h₂ hi]

theorem best_slope (hp : 0 < p) (hm : m ∈ Icc (0 : ℝ) 1) :
    gainSlope p m (bestShare (gainCurve p m)) = 0 := by
  obtain ⟨hl, hr⟩ := (gain_family hp).bestShare_mem hm
  exact (((gain_family hp).best m).2.isLocalMax
    (Icc_mem_nhds hl hr)).hasDerivAt_eq_zero (gainCurve_deriv p m hl)

theorem best_iff_slope (hp : 0 < p) (hm : m ∈ Icc (0 : ℝ) 1) (hb : 0 < b) :
    bestShare (gainCurve p m) = b ↔ gainSlope p m b = 0 := by
  refine ⟨fun he => he ▸ best_slope hp hm, fun he => ?_⟩
  exact (gainSlope_anti hp hm).injOn ((gain_family hp).bestShare_mem hm).1 hb
    ((best_slope hp hm).trans he.symm)

theorem best_gt_entropy (hp : 0 < p) (hm : m ∈ Ico (0 : ℝ) 1) :
    Real.exp (-1) < bestShare (gainCurve p m) := by
  have hm' : m ∈ Icc (0 : ℝ) 1 := ⟨hm.1, hm.2.le⟩
  have h₁ : (p + 1) * Real.exp (-1) ^ p < 1 := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, neg_one_mul, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact Real.add_one_lt_exp hp.ne'
  have h₂ : 0 < gainSlope p m (Real.exp (-1)) := by
    rw [gainSlope, Real.log_exp, neg_neg, sub_self, mul_zero, add_zero]
    exact mul_pos (sub_pos.mpr hm.2) (sub_pos.mpr h₁)
  by_contra! hl
  have h₃ := (gainSlope_anti hp hm').antitoneOn ((gain_family hp).bestShare_mem hm').1
    (Real.exp_pos _) hl
  exact h₂.not_ge (h₃.trans_eq (best_slope hp hm'))

theorem bestShare_anti (hp : 0 < p) :
    StrictAntiOn (fun m => bestShare (gainCurve p m)) (Icc (0 : ℝ) 1) := by
  intro i hi j hj hij
  have hi' := hij.trans_le hj.2
  let b := bestShare (gainCurve p i)
  have hb : Real.exp (-1) < b := best_gt_entropy hp ⟨hi.1, hi'⟩
  have hl := Real.log_lt_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hl
  have h₁ : -Real.log b - 1 < 0 := by linarith only [hl]
  have h₂ : gainSlope p j b < 0 := by
    apply neg_of_mul_neg_right _ (sub_nonneg.mpr hi'.le)
    rw [show (1 - i) * gainSlope p j b =
        (1 - j) * gainSlope p i b + (j - i) * (-Real.log b - 1) by
      unfold gainSlope
      ring, show gainSlope p i b = 0 from best_slope hp hi, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hij) h₁
  by_contra! hle
  have h₃ := (gainSlope_anti hp hj).antitoneOn ((gain_family hp).bestShare_mem hi).1
    ((gain_family hp).bestShare_mem hj).1 hle
  exact h₂.not_ge ((best_slope hp hj).symm.trans_le h₃)

end Rati.Learning
