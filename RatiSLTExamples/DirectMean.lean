/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.DirectVolume
import RatiSLTExamples.NullScales

/-! # Exact means at zero reward with a null and a uniform direct model -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {r p : ℝ}

theorem direct_regular (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Spike.Regular P ProductModel.unitInterval localLoss (scale D)
      (rowRatio D (fun _ i => Xs i) id) :=
  probe_regular (fair_sample hiid D) hd (scale_atTop_iff.mpr ht) measurable_id
    (fun _ hx => abs_le.mpr hx)

private theorem direct_constant (hr : 0 < r) (hp : 0 ≤ p) :
    (2 : ℝ) ^ (p / 2) * (2 ^ (1 / 2 : ℝ) / r * ((1 / 2) / (1 / 2 + p / 2)) *
      (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + p / 2)) = 1 / (r * (p + 1)) := by
  have ht : 0 < (2 : ℝ) := by norm_num
  rw [Real.div_rpow zero_le_one ht.le, Real.one_rpow, Real.rpow_add ht]
  field_simp
  ring

/-- One formula includes direct model probability (p = 0), expected
absolute reward (p = 1), and expected squared reward (p = 2). -/
theorem direct_leading (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) (hp : 0 ≤ p) :
    Tendsto (fun n => (∫ ω, directMoment r p (record D Xs n ω) ∂P) /
      meanScale (scale D n) ^ ((p + 1) / 2)) atTop (𝓝 (1 / (r * (p + 1)))) := by
  have hk : Measurable localLoss := by unfold localLoss; fun_prop
  have hn (x : ℝ) (_ : x ∈ ProductModel.unitInterval) : 0 ≤ localLoss x := by
    unfold localLoss
    positivity
  have hb (x : ℝ) (hx : x ∈ ProductModel.unitInterval) : localLoss x ≤ 1 := by
    have hx' : |x| ≤ 1 := abs_le.mpr hx
    unfold localLoss
    nlinarith only [sq_le_sq.mpr (by simpa using hx' : |x| ≤ |(1 : ℝ)|)]
  have he := ((direct_regular hiid hd ht).power (direct_volume hr) (by positivity)
    (by norm_num) measurableSet_Icc (directPrior_finite r) hk hn hb
    (show 0 ≤ p / 2 by positivity)).const_mul (2 ^ (p / 2))
  rw [direct_constant hr hp] at he
  refine he.congr' ?_
  filter_upwards [(scale_atTop_iff.mpr ht).eventually (eventually_gt_atTop 1)] with n htn
  have htn' := zero_lt_one.trans htn
  have hf (ω : Ω) : 0 < record D Xs n ω 0 := likelihood_pos _ _ _
  simp_rw [fun ω => directMoment_ratio hr p (hf ω), integral_const_mul]
  rw [← mul_div_assoc, laplaceScale, add_sub_cancel_left,
    show (1 / 2 : ℝ) + p / 2 = (p + 1) / 2 by ring, meanScale, Real.rpow_neg htn'.le,
    Real.div_rpow (Real.log_pos htn).le htn'.le, div_eq_inv_mul (Real.log _ ^ _)]
  rfl

theorem mass_leading (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => (∫ ω, mass r D Xs n ω ∂P) / meanScale (scale D n) ^ (1 / 2 : ℝ))
      atTop (𝓝 (1 / r)) := by
  simpa only [directMoment_zero, zero_add, mul_one, mass] using
    direct_leading hiid hr hd ht le_rfl

theorem base_leading (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => (∫ ω, baseCost r D Xs n ω ∂P) / meanScale (scale D n) ^ (3 / 2 : ℝ))
      atTop (𝓝 (1 / (r * 3))) := by
  simpa only [directMoment_two, show (2 : ℝ) + 1 = 3 by norm_num, baseCost, assessment] using
    direct_leading hiid hr hd ht zero_le_two

end Rati.SLT.DiscountProbe.Atom
