/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DriftStability
import RatiSLTExamples.UnstablePriors

/-! # How fast can an unknown amplitude approach its limit?

For power probes the robustness threshold is one half. Above it the
posterior always settles, even under arbitrary predictable changes
in the bounded signal. At and below it very small drifts can realize
the entire interval allowed by the prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open ProductModel ProductModel.Edge ScaleIdentity SignRule Tail
open scoped ENNReal Topology

variable {H : ProbePlan} {μ : Measure ℝ} {a b r p u σ ε : ℝ}
  {U V : ℕ → ℝ} {g : ℝ → ℝ} {j : ℕ} {s : Stream}

variable {α : ℝ}

theorem power_fair (ha : α ≤ 1 / 2) : (powerPlan α).FairGrowth :=
  ae_of_all _ (power_grows ha coord)

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
include hμ

theorem power_finite_stable (ha : 1 / 2 < α) (hg : Continuous g) :
    (powerPlan α).StableUnderDrift μ g := by
  intro J hj
  filter_upwards [(follows_actionLaw _ _).ae_moving_finite (H := powerPlan α) hj] with s hs _
  obtain ⟨z, hz⟩ := hs (by rw [power_growing_iff]; exact ha.not_ge)
  exact hz.continuous_settles hμ (by norm_num) hg

variable (hp : 0 < priorRadius μ) (ha : 0 ≤ α)
include hp ha

theorem power_drift_iff (hg : Continuous g) :
    (powerPlan α).StableUnderDrift μ g ↔
      1 / 2 < α ∨ (∃ p, Balanced μ p) ∨ g (priorRadius μ) = g (-priorRadius μ) := by
  rcases le_or_gt α (1 / 2) with h | h
  · rw [or_iff_right (not_lt.mpr h)]
    exact drift_iff hμ hp hg (power_bounded ha) (power_fair h)
  exact iff_of_true (power_finite_stable hμ h hg) (Or.inl h)

theorem power_signed_iff :
    (powerPlan α).StableUnderDrift μ id ↔ 1 / 2 < α ∨ ∃ p, Balanced μ p := by
  have hh : id (priorRadius μ) ≠ id (-priorRadius μ) := (neg_lt_self hp).ne'
  rw [power_drift_iff hμ hp ha continuous_id, or_iff_left hh]

/-- A deterministic drift, with a bound on the sum of every change.
The same stream realizes every possible mixture simultaneously. -/
theorem power_sharp_range (ha' : α ≤ 1 / 2) (hσ : |σ| = 1) (he : 0 < ε) :
    ∃ U : ℕ → ℝ, FromBelow U (priorRadius μ) ε ∧
      (∃ c < ε, HasSum (fun i => |σ * U (i + 1) - σ * U i|) c) ∧
      ∀ᵐ s ∂streamLaw (fun i => decay α (i + 1) * (σ * U i)),
        EndpointRange μ (fun n => (powerPlan α).signalLikelihood coord n s)
          (lower μ) (upper μ) := by
  obtain ⟨U, hU, hh⟩ := sharp_tail_range hμ (power_bounded ha) (power_fair ha') hσ hp he
  exact ⟨U, hU, hU.variation hσ, by simpa only [powerPlan, fixed_driftLaw] using hh⟩

end Rati.SLT.DiscountProbe.ProbePlan
