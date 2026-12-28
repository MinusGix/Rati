/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginReciprocal
import RatiSLTExamples.ReciprocalPrices

/-! # The missing endpoint of reciprocal calibration

A decisive change in ordinary frequencies occurs at zero. The old
reciprocal conflicts on arbitrarily large fractions of observations.
Keeping the first direct-cost correction restores agreement.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
open SingularLearningTheory ProbabilityTheory
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_origin (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, criticalPlan.OriginPath X ω := by
  filter_upwards [(follows_fair hiid criticalPlan).ae_origin (power_bounded (by norm_num))]
    with ω hh using hh (critical_order X ω)

theorem critical_endpoint (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P,
      (∀ᶠ i in atTop, 1 / criticalPlan.timePath X i ω < criticalPlan.directPath X i ω) ∧
      AllFrequencies Occupation.count (criticalPlan.zeroConflict X ω) ∧
      AllFrequencies Occupation.count (fun i =>
        1 / criticalPlan.timePath X i ω < criticalPlan.directPath X i ω ∧
          criticalPlan.latentPath X i ω < criticalPlan.zeroPrice X ω i) ∧
      Tendsto (fraction Occupation.count (fun i =>
        criticalPlan.conflict X ω i (1 / criticalPlan.timePath X i ω)
          (criticalPlan.originL X ω 0 i))) atTop (𝓝 0) := by
  filter_upwards [critical_origin hiid] with ω h using
    ⟨h.toTypical.direct_zero_price, h.zero_counts, h.zero_latent, h.toTangentPath.zero_repaired⟩

theorem critical_origin_matching (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, Tendsto (fraction Occupation.count
      (criticalPlan.originConflict X ω r)) atTop (𝓝 0) := by
  filter_upwards [critical_origin hiid] with ω h r using h.toTangentPath.origin_match r

theorem critical_reciprocal_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ a ≥ (0 : ℝ),
      Tendsto (fraction Occupation.count (fun i =>
        criticalPlan.conflict X ω i ((1 + a ^ 2) / criticalPlan.timePath X i ω)
          (reciprocalPrice (criticalPlan.timePath X i ω) (logShift a)))) atTop (𝓝 0) ↔
        0 < a := by
  filter_upwards [critical_origin hiid] with ω h a ha
  refine ⟨fun he => ?_, h.toHarmonicPath.reciprocal⟩
  rcases ha.eq_or_lt with rfl | h'
  · simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at he
    exact False.elim (h.zero_counts.not_tendsto 0 he)
  exact h'

end Rati.SLT.DiscountProbe.ProbePlan
