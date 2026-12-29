/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AllocationBound

/-! # An upper bound of one logarithm at equal exposure

The atom may vary and even disappear, provided that a fixed
positive fraction of prior mass remains continuous.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}

theorem switchLog_le_log {q : ℝ} (hq : q < 1) (hp : p.val ≤ q) (hc : 0 ≤ c)
    (hb : 1 + (1 - q)⁻¹ ≤ B) : switchLog p B c ≤ 2 * log B := by
  have hq' := sub_pos.mpr hq
  have hb' : 1 ≤ B := le_trans (le_add_of_nonneg_right (by positivity)) hb
  have ht := zero_lt_one.trans_le hb'
  have hs : 1 - q ≤ (1 - p.val) * (1 + c) :=
    (sub_le_sub_left hp _).trans (le_mul_of_one_le_right (sub_nonneg.mpr p.property.2)
      (le_add_of_nonneg_right hc))
  have hu : 0 < switchUnit p B c := div_pos (hq'.trans_le hs) ht
  have ha : p.val / switchUnit p B c ≤ B * (1 - q)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hu hq', switchUnit, mul_div_cancel₀ _ ht.ne']
    exact (mul_le_of_le_one_left hq'.le p.property.2).trans hs
  have he : 1 + p.val / switchUnit p B c ≤ B ^ 2 := by
    linarith only [ha, hb', mul_le_mul_of_nonneg_left hb ht.le]
  have h := p.property.1
  refine (log_le_log (by positivity) he).trans_eq ?_
  rw [log_pow, Nat.cast_ofNat]

theorem allocation_log (h : S.exposure = V.exposure)
    (hi : BoundedInfo S) (hv : BoundedInfo V) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) {q : ℝ} (hq : q < 1)
    (hp : ∀ᶠ n in atTop, (P n).val ≤ q) :
    (fun n => switchRisk S (P n) n (C n)) =O[atTop] fun n =>
      log (S.exposure n) * switchRisk V (P n) n (C n) := by
  have hh : (fun n => allocationLimit (P n) (S.exposure n) (C n)) =O[atTop]
      fun n => log (S.exposure n) := by
    refine IsBigO.of_bound 3 ?_
    filter_upwards [hc, hp, hs.exposure.eventually (eventually_ge_atTop (1 + (1 - q)⁻¹)),
      (tendsto_log_atTop.comp hs.exposure).eventually (eventually_ge_atTop 1)]
      with n hc' hp' hb hl
    change 1 ≤ log (S.exposure n) at hl
    have hc₀ := zero_le_two.trans hc'
    rw [Real.norm_of_nonneg (allocationLimit_pos _ (S.exposure_nonneg n) hc₀).le,
      Real.norm_of_nonneg (zero_le_one.trans hl), allocationLimit]
    exact (add_le_add hl ((min_le_right _ _).trans (switchLog_le_log hq hp' hc₀ hb))).trans_eq
      (by ring)
  exact (allocation_bound h hi hv P (hs.exposure.eventually (eventually_gt_atTop 0)) hc).trans
    (hh.mul (isBigO_refl _ _))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
