/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalOdds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An eventual disagreement with the more probable model

Take equal prior odds, signal 1 / 2 and safe price 1 / 3. Eventually
the direct model has higher posterior probability. It recommends
deployment. Averaging the two costs recommends safety.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set BinaryEvidence ProductModel
open scoped Topology

theorem example_prices :
    1 / 2 < limitingProb 1 (1 / 2) ∧ 1 / 3 < limitingCost 1 (1 / 2) := by
  have hl := Real.log_two_lt_d9
  have hh := Real.log_two_gt_d9
  have hp : 0 < 1 + Real.log 2 := by linarith
  rw [limitingCost, limitingProb_eq (by norm_num), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    one_div (2 : ℝ), Real.log_inv, neg_neg, one_mul, one_div (1 + Real.log 2), inv_mul_eq_div]
  rw [← one_div (1 + Real.log 2), lt_div_iff₀ hp, lt_div_iff₀ hp]
  constructor <;> linarith only [hl]

theorem map_disagrees {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} {b : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) (1 / 2) X)
    (hb : b ∈ Icc 0 (1 / 2)) (ha : ∀ᵐ a ∂ν, 0 ≤ a) (hp : PolynomialMass ν b) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      let F := fullLikelihood ν (history X n ω)
      1 / 2 < directProb 1 F ∧ directCost F < 1 / 3 ∧ 1 / 3 < rewardCost 1 2 F := by
  have hx : |(1 : ℝ) / 2| ≤ 1 := by norm_num
  have hx' : (1 : ℝ) / 2 ≠ 0 := by norm_num
  filter_upwards [model_limits hs hb hx hx' ha hp,
    decision_limits hs hb hx hx' ha hp] with ω h h'
  obtain ⟨hd, hl⟩ := h.2 1 zero_le_one _ tendsto_const_nhds
  have ht := h'.1
  simp_rw [direct_model_full] at ht
  exact (hd.eventually (lt_mem_nhds example_prices.1)).and
    ((ht.eventually (gt_mem_nhds (by norm_num : ((1 : ℝ) / 2) ^ 2 < 1 / 3))).and
      (hl.eventually (lt_mem_nhds example_prices.2)))

end Rati.SLT.DiscountProbe.Ages.SpeedBand
