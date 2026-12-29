/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardSupport

/-! # Absolute powers on the reward interval

We allow all locally integrable powers, including densities with an
integrable singularity at the origin. Values at zero are immaterial
for integration against Lebesgue measure.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {x a : ℝ}

def absPower (a : ℝ) (x : ℝ) := |x| ^ a

theorem absPower_nonneg (a x : ℝ) : 0 ≤ absPower a x := Real.rpow_nonneg (abs_nonneg _) _

theorem absPower_pos (a : ℝ) (hx : x ≠ 0) : 0 < absPower a x :=
  Real.rpow_pos_of_pos (abs_pos.mpr hx) _

theorem absPower_measurable (a : ℝ) : Measurable (absPower a) := by
  unfold absPower
  fun_prop

theorem absPower_continuous (ha : 0 ≤ a) : Continuous (absPower a) :=
  (Real.continuous_rpow_const ha).comp continuous_abs

theorem absPower_add (a b : ℝ) (hx : x ≠ 0) :
    absPower (a + b) x = absPower a x * absPower b x :=
  Real.rpow_add (abs_pos.mpr hx) _ _

theorem absPower_one (x : ℝ) : absPower 1 x = |x| := Real.rpow_one _

theorem absPower_neg_one (x : ℝ) : absPower (-1) x = reciprocalWeight x := by
  rw [absPower, Real.rpow_neg_one, reciprocalWeight]

theorem absPower_sq (x : ℝ) : absPower 2 x = x ^ 2 := by
  rw [absPower, Real.rpow_two, sq_abs]

theorem absPower_neg (a x : ℝ) : absPower a (-x) = absPower a x := by
  simp [absPower]

theorem absPower_interval (ha : -1 < a) :
    IntervalIntegrable (absPower a) volume 0 1 := by
  refine IntervalIntegrable.congr ?_ (intervalIntegral.intervalIntegrable_rpow' ha)
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  rw [absPower, abs_of_pos hx.1]

theorem absPower_negative (ha : -1 < a) :
    IntervalIntegrable (absPower a) volume (-1) 0 := by
  rw [IntervalIntegrable.iff_comp_neg, neg_neg, neg_zero]
  simpa only [absPower_neg] using (absPower_interval ha).symm

theorem absPower_integrable :
    IntegrableOn (absPower a) unitInterval ↔ -1 < a := by
  constructor
  · intro hi
    apply (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp
    have hsub : Ioo (0 : ℝ) 1 ⊆ unitInterval :=
      fun _ hx => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1.le, hx.2.le⟩
    refine (hi.mono_set hsub).congr_fun ?_ measurableSet_Ioo
    intro x hx
    rw [absPower, abs_of_pos hx.1]
  intro ha
  rw [unitInterval, ← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (absPower_negative ha).trans (absPower_interval ha)

theorem absPower_integral (ha : -1 < a) :
    (∫ x in unitInterval, absPower a x) = 2 / (a + 1) := by
  have he : (∫ x in (0 : ℝ)..1, absPower a x) = 1 / (a + 1) := by
    have hh : EqOn (absPower a) (fun x => x ^ a) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      intro x hx
      rw [absPower, abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr hh, integral_rpow (Or.inl ha), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero]
  have hh := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (absPower a)
  simp only [absPower_neg, neg_zero] at hh
  rw [unitInterval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (absPower_negative ha) (absPower_interval ha),
    ← hh, he]
  ring

end Rati.SLT.ProductModel
