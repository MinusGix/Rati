/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointMerging

/-! # Priors with disjoint supports off one atom, up to null sets

The posterior total variation is exactly the larger of the two
posterior probabilities off the common atom. The separating
event can be chosen before seeing the data.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] (P : LawFamily W Y)
    {π ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {x : W} {y : Y}

theorem posteriorTV_comm (π ν : Measure W) (y : Y) :
    P.posteriorTV π ν y = P.posteriorTV ν π y := by
  unfold posteriorTV
  simp_rw [abs_sub_comm (P.posteriorEvent π _ y)]

variable [MeasurableSingletonClass W]

theorem posteriorTV_lower (hs : π.restrict {x}ᶜ ⟂ₘ ν.restrict {x}ᶜ)
    (hp : 0 < P.average π y) (hq : 0 < P.average ν y) :
    P.outside ν x y ≤ P.posteriorTV π ν y := by
  have ht := hs.measurableSet_nullSet.inter (measurableSet_singleton x).compl
  have h := P.le_posteriorTV π ν ht y
  have h₁ : P.posteriorEvent π (hs.nullSet ∩ {x}ᶜ) y = 0 := by
    apply mul_left_cancel₀ hp.ne'
    rw [P.posteriorEvent_mul ht, ← Measure.restrict_restrict hs.measurableSet_nullSet,
      hs.restrict_nullSet, integral_zero_measure, mul_zero]
  have h₂ : P.posteriorEvent ν (hs.nullSet ∩ {x}ᶜ) y = P.outside ν x y := by
    apply mul_left_cancel₀ hq.ne'
    rw [P.posteriorEvent_mul ht, ← Measure.restrict_restrict hs.measurableSet_nullSet,
      hs.restrict_nullSet', outside, P.posteriorEvent_mul (measurableSet_singleton _).compl]
  rw [h₁, h₂, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

theorem posteriorTV_eq_max (hs : π.restrict {x}ᶜ ⟂ₘ ν.restrict {x}ᶜ)
    (hp : 0 < π.real {x}) (hq : 0 < ν.real {x}) (hy : 0 < P.law x y) :
    P.posteriorTV π ν y = max (P.outside π x y) (P.outside ν x y) := by
  have h₁ := P.average_pos_of_atom hp hy
  have h₂ := P.average_pos_of_atom hq hy
  refine le_antisymm (P.posteriorTV_le_max hp hq hy)
    (max_le ?_ (P.posteriorTV_lower hs h₁ h₂))
  rw [P.posteriorTV_comm]
  exact P.posteriorTV_lower hs.symm h₂ h₁

end Rati.SLT.LawFamily
