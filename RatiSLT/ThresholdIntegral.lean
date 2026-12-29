/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Average loss around a moving threshold

The first absolute moment of a Gaussian kernel on the unit
interval is bounded uniformly in the location of its center.
A lower bound on any subinterval gives a bound on the average.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open MeasureTheory Set Filter Real
open scoped Topology

variable {r a b v : ℝ}

theorem signed_kernel (hr : 0 < r) (a b : ℝ) :
    (∫ x in a..b, x * exp (-r * x ^ 2)) =
      exp (-r * a ^ 2) / (2 * r) - exp (-r * b ^ 2) / (2 * r) := by
  rw [← neg_sub_neg (exp (-r * b ^ 2) / (2 * r)), ← neg_div, ← neg_div]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -exp (-r * x ^ 2) / (2 * r)) ?_
    ((show Continuous fun x : ℝ => x * exp (-r * x ^ 2) by fun_prop).intervalIntegrable _ _)
  intro x _
  convert (((((hasDerivAt_id' x).pow 2).const_mul (-r)).exp).neg.div_const (2 * r))
    using 1
  norm_num
  field_simp

theorem threshold_integral (hr : 0 < r) (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ u : unitInterval, |u.val - v| * exp (-r * (u.val - v) ^ 2)) ≤ 1 / r := by
  let f := fun x : ℝ => |x| * exp (-r * x ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  change (∫ u : unitInterval, f (u.val - v)) ≤ _
  rw [integral_subtype measurableSet_Icc (fun u => f (u - v)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right f,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0)
      (hf.intervalIntegrable _ _)]
  have ha : EqOn f (fun x => -(x * exp (-r * x ^ 2))) (uIcc (0 - v) 0) := by
    rw [uIcc_of_le (sub_le_self _ hv.1)]
    intro x hx
    simp only [f, abs_of_nonpos hx.2, neg_mul]
  have hb : EqOn f (fun x => x * exp (-r * x ^ 2)) (uIcc 0 (1 - v)) := by
    rw [uIcc_of_le (sub_nonneg.mpr hv.2)]
    intro x hx
    simp only [f, abs_of_nonneg hx.1]
  rw [intervalIntegral.integral_congr ha, intervalIntegral.integral_congr hb,
    intervalIntegral.integral_neg, signed_kernel hr, signed_kernel hr]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero]
  field_simp
  linarith only [exp_pos (-(r * (0 - v) ^ 2)), exp_pos (-(r * (1 - v) ^ 2))]

theorem interval_floor {f : unitInterval → ℝ} (hf : Continuous f) (hn : ∀ u, 0 ≤ f u)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hl : ∀ u : unitInterval, u.val ∈ Icc a b → r ≤ f u) :
    (b - a) * r ≤ ∫ u, f u := by
  let c : unitInterval := ⟨a, ha, hab.trans hb⟩
  let d : unitInterval := ⟨b, ha.trans hab, hb⟩
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h : (∫ _ in Icc c d, r) ≤ ∫ u, f u := by
    refine (setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Icc
      (fun u hu => hl u hu)).trans ?_
    exact integral_mono_measure Measure.restrict_le_self (.of_forall hn) hi
  rw [setIntegral_const, smul_eq_mul, Measure.real, unitInterval.volume_Icc] at h
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h

end Rati.SLT.LawFamily
