/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MixedPrediction
import Rati.Learning.ModalAction
import RatiSLTExamples.MaximumPrice
import Rati.Math.CappedRates

/-! # Worst-case lower bounds for randomized predictors

Rounding a conditional distribution on two signs to its
mode preserves all the conditional bounds up to a factor
of two. This gives a minimax obstruction at every horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {C : ℕ → ℝ} {f : Predictor S}

theorem pointRisk_nonneg (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ)
    (v : unitInterval) : 0 ≤ pointRisk S C f n v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ProbDist.nonneg _ _)
    ((prediction.bounded _).mixed.nonneg _ _)

theorem mixedMaximum_nonneg (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    0 ≤ mixedMaximum S C f n :=
  (pointRisk_nonneg S C f n 0).trans (pointRisk_le f n C 0)

theorem round_maximum (f : Predictor S) (hc : 0 ≤ C n) :
    segmentMaximum S n (C n) (fun y => (f n y).modalAction) ≤ 2 * mixedMaximum S C f n := by
  obtain ⟨v, hv⟩ := (segmentMaximum_spec S n hc fun y => (f n y).modalAction).1
  have he := (S.pooled n (equalMeanPath 0 v)).modalAction_risk (f n)
    ((prediction.bounded (C n)).nonneg (equalMeanPath 0 v))
  rw [Fintype.card_bool, Nat.cast_ofNat] at he
  rw [← hv]
  exact he.trans (mul_le_mul_of_nonneg_left (pointRisk_le f n C v) zero_le_two)

theorem mixed_minimax (hi : BoundedInfo S) :
    ∃ a > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (C : ℕ → ℝ), 2 ≤ C n → ∀ f : Predictor S,
      a * segmentRate (S.exposure n) (C n) ≤ mixedMaximum S C f n := by
  obtain ⟨a, ha, h⟩ := segment_lower hi
  refine ⟨a / 2, by positivity, fun n hn C hc f => ?_⟩
  have hh := (h n hn _ hc _).trans (round_maximum f (zero_le_two.trans hc))
  linarith only [hh]

theorem resolution_necessary (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (ht : Tendsto (mixedMaximum S C f) atTop (𝓝 0)) :
    Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) := by
  obtain ⟨a, ha, h⟩ := mixed_minimax hi
  have he := ht.div_const a
  rw [zero_div] at he
  apply (Rati.Math.tendsto_min_zero_iff zero_lt_one).mp
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [hc] with n hn
    exact le_min zero_le_one (resolutionCost_nonneg _ (zero_le_two.trans hn))
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc] with n hn hc'
  exact (le_div_iff₀' ha).mpr (h n hn C hc' f)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
