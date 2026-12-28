/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ModelEffectProfile
import RatiSLTExamples.DirectMean
import RatiSLTExamples.NullTransition

/-! # The full arithmetic transition curve at a null reward -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {r p : ℝ}
open Asymptotics
variable {R : ℕ → ℝ} {c : ℝ}

theorem mean_ratio_limit (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => (∫ ω, baseCost r D Xs n ω ∂P) / (∫ ω, mass r D Xs n ω ∂P) /
      (meanScale (scale D n) / 3)) atTop (𝓝 1) := by
  have he := ((base_leading hiid hr hd ht).div (mass_leading hiid hr hd ht)
    (by positivity)).mul_const 3
  rw [show (1 / (r * 3)) / (1 / r) * 3 = 1 by field_simp] at he
  refine he.congr' ?_
  filter_upwards [(scale_atTop_iff.mpr ht).eventually (eventually_gt_atTop 1)] with n hn
  have hp : 0 < meanScale (scale D n) :=
    div_pos (Real.log_pos hn) (zero_lt_one.trans hn)
  rw [Pi.div_apply, div_div_div_comm, ← Real.rpow_sub hp, show (3 : ℝ)/2 - 1/2 = 1 by norm_num,
    Real.rpow_one, div_div_eq_mul_div]
  ring

/-- The approximation holds for arbitrary changing deterministic
nonnegative odds, including odds with no limiting scale. -/
theorem mean_profile (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) (hR : ∀ᶠ n in atTop, 0 ≤ R n) :
    Tendsto (fun n => meanEffect P r D Xs n (R n) -
      ModelEffect.fraction (R n) (meanScale (scale D n) / 3)) atTop (𝓝 0) := by
  have hh : ∀ᶠ n in atTop, ModelEffect.Bounds (∫ ω, baseCost r D Xs n ω ∂P)
      (∫ ω, assessment r D Xs n (R n) ω ∂P) (∫ ω, mass r D Xs n ω ∂P) (R n)
      (ceiling (scale D n)) := by
    filter_upwards [hR, ht.eventually (eventually_ge_atTop 1)] with n hρ he
    exact mean_bounds hiid hr (hd n) he hρ
  have hu := scale_atTop_iff.mpr ht
  have hs := ((isTheta_refl (fun n => 1 + 2 * ceiling (scale D n)) atTop).mul
    (mean_order hiid hr hd)).tendsto_zero_iff.mpr (ceiling_negligible.2.comp hu)
  refine ModelEffect.profile hh hs ?_ (mean_ratio_limit hiid hr hd ht)
  filter_upwards [hu.eventually (eventually_gt_atTop 1)] with n hn
  exact div_pos (div_pos (Real.log_pos hn) (zero_lt_one.trans hn)) (by norm_num)

/-- No slack in the comparison. The null-to-direct prior odds r cancel
for every fixed r > 0. -/
theorem mean_limit_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) (hc : 0 ≤ c) :
    Tendsto (fun n => meanEffect P r D Xs n (R n)) atTop (𝓝 (3 * c / (2 + 3 * c))) ↔
      Tendsto (fun n => R n * scale D n / Real.log (scale D n)) atTop (𝓝 c) := by
  have hp := mean_profile hiid hr hd ht hR
  have hv : ∀ᶠ n in atTop, 0 < meanScale (scale D n) / 3 := by
    filter_upwards [(scale_atTop_iff.mpr ht).eventually (eventually_gt_atTop 1)] with n hn
    exact div_pos (div_pos (Real.log_pos hn) (zero_lt_one.trans hn)) (by norm_num)
  have hh := ModelEffect.fraction_limit_iff hv hR (show 0 ≤ 3 * c by positivity)
  have he (n : ℕ) : R n / (meanScale (scale D n) / 3) =
      3 * (R n * scale D n / Real.log (scale D n)) := by
    simp only [meanScale, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simp_rw [he] at hh
  constructor
  · intro hm
    have h := (hh.mp (by simpa only [sub_sub_cancel, sub_zero] using hm.sub hp)).const_mul (1 / 3)
    simpa only [← mul_assoc, show (1 : ℝ) / 3 * 3 = 1 by norm_num, one_mul] using h
  · intro hm
    simpa only [sub_add_cancel, zero_add] using hp.add (hh.mpr (hm.const_mul 3))

end Rati.SLT.DiscountProbe.Atom
