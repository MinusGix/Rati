/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardIdentification
import RatiSLTExamples.DecisionStream

/-! # Full prior recovery under power decay -/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter

variable {Ω : Type*} {α : RationalSignal → ℝ} {X : RationalSignal → ℕ → Ω → Bool}

theorem power_recovers_rewards [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : ∀ q, α q ∈ Icc (0 : ℝ) (1 / 2))
    (hx : ∀ q, Follows P (powerPlan (α q)) (signalValue q) (X q)) :
    ∀ᵐ ω ∂P, RecoversRewards (fun q => powerPlan (α q)) X ω := by
  filter_upwards [ae_recovers_rewards (H := fun q => powerPlan (α q))
    hx (fun q => power_bounded (ha q).1)] with ω hh
  exact hh fun q => power_grows (ha q).2 (X q) ω

theorem critical_recovers_rewards :
    ∀ᵐ ω ∂experimentLaw (fun _ => 1 / 2),
      RecoversRewards (fun _ => powerPlan (1 / 2)) rowActions ω :=
  power_recovers_rewards (α := fun _ => 1 / 2)
    (fun _ => ⟨by norm_num, le_rfl⟩) (row_follows _)

end Rati.SLT.DiscountProbe.ProbePlan
