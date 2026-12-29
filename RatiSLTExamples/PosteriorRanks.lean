/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalRanks
import RatiSLTExamples.CriticalPrices

/-! # Repeated coverage under vanishing discount mismatch

On the critical schedule, each doubling of offset Fisher information
has equal weight. The true signal lies in the central 95 percent of
the posterior with limiting frequency 95 percent. The event works
simultaneously for all admissible prior densities.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open Fisher
variable {f : ℝ → ℝ}
variable {α : ℝ}
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_normal (ha : α ∈ Icc (0 : ℝ) (1 / 2)) (hu : |u| ≤ 1)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, (powerPlan α).NormalSignal u X ω := by
  filter_upwards [hx.ae_normal_signal (power_bounded ha.1) hu] with ω hh
  exact hh (power_grows ha.2 X ω)

theorem critical_coverage (hu : |u| < 1) (hx : Follows P criticalPlan u X) :
    ∀ᵐ ω ∂P, ∀ f, LocalPrior f u →
      Tendsto (fraction (criticalPlan.fisherStep u X ω) (fun i =>
        criticalPlan.credibility X ω f (Iic u) i ∈ Icc (1 / 40) (39 / 40)))
        atTop (𝓝 (19 / 20)) := by
  filter_upwards [power_normal (by constructor <;> norm_num) hu.le hx] with ω h f hf
  rw [show (19 : ℝ) / 20 = 39 / 40 - 1 / 40 by norm_num]
  exact h.coverage hu hf (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)

theorem critical_magnitude (hu : |u| < 1) (hn : u ≠ 0) (hx : Follows P criticalPlan u X) :
    ∀ᵐ ω ∂P, (∀ p ∈ Icc (0 : ℝ) 1, MapClusterPt p atTop (criticalPlan.radialMass u X ω)) ∧
      TendstoUniformlyOn (fun n p => fraction (criticalPlan.fisherStep u X ω)
        (fun i => criticalPlan.radialMass u X ω i < p) n) id atTop (Icc 0 1) := by
  filter_upwards [power_normal (by constructor <;> norm_num) hu.le hx] with ω h
  have hh := h.radial_rank hu hn
  exact ⟨fun _ hp => hh.cluster h.weights hp, hh.strict_curve h.weights⟩

end Rati.SLT.DiscountProbe.ProbePlan
