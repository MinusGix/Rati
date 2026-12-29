/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriceRadius

/-! # A single two-sided rate for all prices and all atom masses

All constants are independent of the horizon, the prior mass and
the price. The two bounds use the same radius even when the KL
divergence at the oracle switch is very near the prior budget.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {C : ℕ → ℝ}

theorem sharp_switch_bounds (hi : BoundedInfo S) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ),
      2 ≤ c → a * priceProfile S p n c ≤ switchRisk S p n c ∧
        switchRisk S p n c ≤ b * priceProfile S p n c := by
  obtain ⟨k, hk, L, hL, hg⟩ := contamination_geometry hi
  obtain ⟨d, hd, hl⟩ := switch_scale_lower hi
  have hd' : 0 < d / 4 := by positivity
  refine ⟨4 * lowerFactor k L (d / 4), mul_pos (by norm_num) (lowerFactor_pos hk hL hd'),
    4 * upperFactor k L, mul_pos (by norm_num) (upperFactor_pos _ _), fun n hn p c hc => ?_⟩
  have hc' := zero_le_two.trans hc
  rcases p.property.2.lt_or_eq with hp|hp
  · have hs : 0 < switchUnit p (S.exposure n) c :=
      div_pos (mul_pos (sub_pos.mpr hp) (by positivity)) hn
    have hu := switchLog_nonneg p hn.le hc'
    have hw : 0 < switchPoint c := by unfold switchPoint; positivity
    have hr := priceRadius_spec hi p n hc'
    let f := (S.pooledFamily n).posteriorAction
      (equalMeanPrior p uniformWeight 0 : Measure Population) (prediction.regret c)
    let R := fun q => Switch.loss (contaminationLaw S n) q
      (S.exposure n) (switchLog p (S.exposure n) c) (switchPoint c)
    have he : switchRisk S p n c = 4 * switchUnit p (S.exposure n) c * R f :=
      price_policy hp hn hc' f
    constructor
    · have hf : d / 4 * min (S.exposure n * switchPoint c ^ 2) 1 ≤ R f := by
        have hh := hl n hn p c hc
        rw [he, mul_assoc d, ← switchUnit_min p hn hc'] at hh
        apply (mul_le_mul_iff_right₀ hs).mp
        unfold switchDistance at hh
        linarith only [hh]
      rw [he, priceProfile]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        ((hg n).radius_lower f hn hk hL hd' hu hr hw.le hf)
        (by positivity : 0 ≤ 4 * switchUnit p (S.exposure n) c))
      ring
    obtain ⟨q, hq⟩ := (hg n).radius_upper hn hk hL hu hr hw (switch_third hc)
    refine ((S.pooledFamily n).optimalRisk_le (prediction.bounded c) q).trans ?_
    rw [price_policy hp hn hc' q, priceProfile]
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)
  have hr : 0 ≤ switchRisk S p n c :=
    (S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _
  have hz := (switch_fixed p hn hc').2
  simpa [priceProfile, switchUnit, hp] using And.intro hr hz

theorem sharp_switch_rate (hi : BoundedInfo S) (P : ℕ → unitInterval)
    (hn : ∀ᶠ n in atTop, 0 < S.exposure n) (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    (fun n => switchRisk S (P n) n (C n)) =Θ[atTop]
      fun n => priceProfile S (P n) n (C n) := by
  obtain ⟨a, ha, b, _, he⟩ := sharp_switch_bounds hi
  constructor
  · refine IsBigO.of_bound b ?_
    filter_upwards [hn, hc] with n h h'
    rw [Real.norm_of_nonneg (priceProfile_nonneg _ h.le (zero_le_two.trans h')),
      Real.norm_of_nonneg (show 0 ≤ switchRisk S (P n) n (C n) from
        (S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _)]
    exact (he n h _ _ h').2
  refine IsBigO.of_bound a⁻¹ ?_
  filter_upwards [hn, hc] with n h h'
  rw [Real.norm_of_nonneg (priceProfile_nonneg _ h.le (zero_le_two.trans h')),
    Real.norm_of_nonneg (show 0 ≤ switchRisk S (P n) n (C n) from
      (S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _), le_inv_mul_iff₀ ha]
  exact (he n h _ _ h').1

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
