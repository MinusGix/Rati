/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TangentShifts
import RatiSLTExamples.ReciprocalPrices

/-! # Two decision prices at critical decay

Use dⱼ = 1/√j and the ordinary fair action history. The agreement
direction holds for all positive cutoffs simultaneously. The converse
is on a single probability-one event for each fixed positive cutoff.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
open SingularLearningTheory ProbabilityTheory
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_tangent (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ a > (0 : ℝ), ∀ u v, logSlope a * u = a * v →
      Tendsto (fraction Occupation.count (criticalPlan.shiftConflict X ω a u v)) atTop (𝓝 0) := by
  filter_upwards [(follows_fair hiid criticalPlan).ae_tangent (power_bounded (by norm_num))]
    with ω hh a ha u v he
  rw [criticalPlan.shift_eq X ω ha, (shift_rule ha u v).mpr he]
  exact (hh (critical_order X ω)).match_limit ha _

theorem critical_boundary (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (ha : 0 < a) :
    ∀ᵐ ω ∂P, criticalPlan.BoundaryPath X ω a := by
  filter_upwards [(follows_fair hiid criticalPlan).ae_boundary_path (power_bounded
    (by norm_num)) ha] with ω hh using hh (critical_order X ω)

theorem critical_shifts (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∀ u v,
      (Tendsto (fraction Occupation.count (criticalPlan.shiftConflict X ω a u v)) atTop (𝓝 0) ↔
        logSlope a * u = a * v) ∧
      (logSlope a * u ≠ a * v →
        AllFrequencies Occupation.count (criticalPlan.shiftConflict X ω a u v)) := by
  filter_upwards [critical_boundary hiid ha] with ω h u v using
    ⟨h.shift_iff _ _, h.shift_mismatch⟩

theorem critical_powers (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∀ r c,
      (Tendsto (fraction Occupation.count (criticalPlan.powerConflict X ω a r c)) atTop (𝓝 0) ↔
        c = 0 ∨ 1 / 2 < r) ∧
      (r ≤ 1 / 2 → c ≠ 0 →
        AllFrequencies Occupation.count (criticalPlan.powerConflict X ω a r c)) := by
  filter_upwards [critical_boundary hiid ha] with ω h r c using
    ⟨h.power_iff _ _, h.power_mismatch⟩

end Rati.SLT.DiscountProbe.ProbePlan
