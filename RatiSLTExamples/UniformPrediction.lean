/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PurePrediction

/-! # A uniform consistency criterion for moving prices and priors

One resolution must have vanishing cost, the continuous
component must be present eventually, and the cost of the
displaced switch must vanish. No regularity of either
sequence is required.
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

theorem posterior_maximum_iff (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    Tendsto (fun n => posteriorMaximum S (P n) n (C n)) atTop (𝓝 0) ↔
    (∀ᶠ n in atTop, (P n).val < 1) ∧
      Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) ∧
      Tendsto (fun n => populationShift S (P n) n (C n)) atTop (𝓝 0) := by
  have hn := hs.exposure.eventually (eventually_gt_atTop 0)
  obtain ⟨K, _, he⟩ := maximum_price_bounds hi
  constructor
  · intro hr
    have hp : ∀ᶠ n in atTop, (P n).val < 1 := by
      filter_upwards [hn, hc, hr.eventually (gt_mem_nhds zero_lt_one)] with n h c hh
      refine (P n).property.2.lt_of_ne ?_
      intro hx
      rw [pure_maximum hx h (zero_le_two.trans c)] at hh
      linarith
    have ht := resolutionCost_necessary hi hs hc (fun n => posteriorSwitch S (P n) n (C n)) hr
    refine ⟨hp, ht, squeeze_zero'
      (g := fun n => 2 * (posteriorMaximum S (P n) n (C n) +
        K * resolutionCost (S.exposure n) (C n))) (hc.mono fun _ h =>
      populationShift_nonneg _ _ _ (zero_le_two.trans h)) ?_ ?_⟩
    · filter_upwards [hn, hp, hc] with n h p c using (he n h _ p _ c).1
    simpa only [mul_zero, add_zero] using (hr.add (ht.const_mul K)).const_mul 2
  rintro ⟨hp, ht, hg⟩
  refine squeeze_zero' (g := fun n => 6 * populationShift S (P n) n (C n) +
    K * resolutionCost (S.exposure n) (C n)) (hc.mono fun _ h =>
    segmentMaximum_nonneg _ _ (zero_le_two.trans h) _) ?_ ?_
  · filter_upwards [hn, hp, hc] with n h p c using (he n h _ p _ c).2
  simpa only [mul_zero, add_zero] using (hg.const_mul 6).add (ht.const_mul K)

theorem segment_possible_iff (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    (∃ f : ∀ n, S.Retained n → Bool,
      Tendsto (fun n => segmentMaximum S n (C n) (f n)) atTop (𝓝 0)) ↔
    Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) := by
  refine ⟨fun ⟨f, h⟩ => resolutionCost_necessary hi hs hc f h, fun ht => ?_⟩
  refine ⟨fun n => posteriorSwitch S 0 n (C n),
    (posterior_maximum_iff hi hs (fun _ => 0) hc).mpr ⟨.of_forall fun _ => zero_lt_one, ht,
      tendsto_const_nhds.congr' ?_⟩⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc] with n hn h
  rw [populationShift, zero_effective hi hn (zero_le_two.trans h), sub_self, mul_zero]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
