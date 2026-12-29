/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ThresholdBounds

/-! # Regret as a function of the switch

For any observation rule and any continuous family of data
laws, uniform integrated regret minus the squared threshold
divided by two is affine. Moving the switch by a costs at most
twice the risk at the design point plus a squared.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Real
open scoped Topology

variable {Y : Type*} [Fintype Y] {P : unitInterval → ProbDist Y ℝ}
    {u v : unitInterval} {r a b : ℝ} {f : Y → Bool}
variable {w : ℝ}

theorem integral_ramp (hb : b ∈ Icc (0 : ℝ) 1) :
    (∫ x : unitInterval, max (b - x.val) 0) = b ^ 2 / 2 := by
  have hf : Continuous fun u : ℝ => max (b - u) 0 := by fun_prop
  have ha : EqOn (fun u : ℝ => max (b - u) 0) (fun u => b - u) (uIcc 0 b) := by
    rw [uIcc_of_le hb.1]
    exact fun _ hx => max_eq_left (sub_nonneg.mpr hx.2)
  have hz : EqOn (fun u : ℝ => max (b - u) 0) (fun _ => 0) (uIcc b 1) := by
    rw [uIcc_of_le hb.2]
    exact fun _ hx => max_eq_right (sub_nonpos.mpr hx.1)
  rw [integral_subtype measurableSet_Icc (fun u : ℝ => max (b - u) 0),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ b)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_congr ha,
    intervalIntegral.integral_congr hz, intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous fun x : ℝ => x from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp
  ring

theorem cutRisk_affine (P : unitInterval → ProbDist Y ℝ) (f : Y → Bool)
    (w : ℝ) (u : unitInterval) :
    cutRisk P f w u = max (w - u.val) 0 +
      (u.val - w) * (P u).expect (fun y => if f y then 1 else 0) := by
  rw [← ProbDist.expect_const_mul, ← (P u).expect_const (max _ _), ← ProbDist.expect_add]
  refine congrArg (P u).expect (funext fun y => ?_)
  cases f y <;> simp only [cutLoss, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
    mul_one]
  rcases le_total w u.val with ha|ha
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr ha), zero_add]
  rw [max_eq_right (sub_nonpos.mpr ha), max_eq_left (sub_nonneg.mpr ha)]
  ring

theorem cutRisk_shift (h : ∀ y, Continuous fun u => P u y) (f : Y → Bool)
    (hw : w ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : w + 2 * a ≤ 1) :
    (∫ u, cutRisk P f w u) + (∫ u, cutRisk P f (w + 2 * a) u) =
      2 * (∫ u, cutRisk P f (w + a) u) + a ^ 2 := by
  let D := fun b u => cutRisk P f b u - max (b - u.val) 0
  have hi (b) : Integrable (D b) volume :=
    ((cutRisk_continuous h b f).sub (by fun_prop)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hd (b) (hm : b ∈ Icc (0 : ℝ) 1) :
      (∫ u, D b u) = (∫ u, cutRisk P f b u) - b ^ 2 / 2 := by
    unfold D
    rw [integral_sub ((cutRisk_continuous h b f).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((show Continuous fun u : unitInterval => max (b - u.val) 0 by
        fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)), integral_ramp hm]
  have he : (∫ u, D w u) + (∫ u, D (w + 2 * a) u) = 2 * (∫ u, D (w + a) u) := by
    rw [← integral_add (hi _) (hi _), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [D, cutRisk_affine]
    ring
  rw [hd _ hw, hd _ ⟨by linarith [hw.1], hb⟩,
    hd _ ⟨by linarith [hw.1], by linarith⟩] at he
  linarith only [he]

theorem cutRisk_zero (P : unitInterval → ProbDist Y ℝ) (f : Y → Bool) (hw : 0 ≤ w) :
    cutRisk P f w 0 = w * (1 - (P 0).expect fun y => if f y then 1 else 0) := by
  rw [cutRisk_affine, show (0 : unitInterval).val = 0 from rfl, sub_zero, max_eq_left hw]
  ring

theorem shifted_bounds (h : ∀ y, Continuous fun u => P u y)
    (hw : w ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : w + 2 * a ≤ 1)
    (hv : 0 < w + a) (hr : 0 < r)
    (ht : ∀ u : unitInterval, cutRisk P f (w + a) u ≤
      |u.val - (w + a)| * exp (-r * (u.val - (w + a)) ^ 2)) :
    cutRisk P f w 0 ≤ w * exp (-r * (w + a) ^ 2) ∧
      (∫ u, cutRisk P f w u) ≤ 2 * (1 / r) + a ^ 2 := by
  constructor
  · have hh := ht 0
    rw [cutRisk_zero _ _ hv.le, show (0 : unitInterval).val = 0 from rfl, zero_sub, neg_sq,
      abs_neg, abs_of_pos hv] at hh
    rw [cutRisk_zero P f hw.1]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hv).mp hh) hw.1
  have he := cutRisk_upper h hr ⟨hv.le, by linarith⟩ ht
  have hn := integral_nonneg (μ := volume) (cutRisk_nonneg P f (w + 2 * a))
  linarith only [cutRisk_shift h f hw ha hb, he, hn]

end Rati.SLT.LawFamily
