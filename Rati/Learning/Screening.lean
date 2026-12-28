/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MassShare

/-! # Comparing retention under two sampling weights

A randomized rule retains record ω with probability U ω. Its retained
share of a report f is the expectation of U under the law tilted by f.
The rule can use the entire record, with no sufficiency assumption.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U V : Ω → ℝ} {b : ℝ}

structure SamplingWeight (P : Measure Ω) (f : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ f ω
  finite : Integrable f P
  pos : 0 < ∫ ω, f ω ∂P

structure Retention (U : Ω → ℝ) : Prop where
  measurable : Measurable U
  unit : ∀ ω, U ω ∈ Icc (0 : ℝ) 1

def belowScore (Z : Ω → ℝ) (b : ℝ) := {ω | Z ω ≤ b}.indicator (fun _ => (1 : ℝ))

theorem Retention.event {G : Set Ω} (hG : MeasurableSet G) :
    Retention (G.indicator (fun _ => (1 : ℝ))) := by
  refine ⟨measurable_const.indicator hG, fun ω => ?_⟩
  by_cases h : ω ∈ G <;> simp [h]

theorem Retention.below (hz : Measurable Z) (b : ℝ) : Retention (belowScore Z b) :=
  event (measurableSet_le hz measurable_const)

theorem Retention.compl (hu : Retention U) : Retention (fun ω => 1 - U ω) :=
  ⟨measurable_const.sub hu.measurable, fun ω =>
    ⟨sub_nonneg.mpr (hu.unit ω).2, sub_le_self _ (hu.unit ω).1⟩⟩

theorem Retention.mul (hu : Retention U) (hv : Retention V) : Retention (fun ω => U ω * V ω) :=
  ⟨hu.measurable.mul hv.measurable, fun ω => ⟨mul_nonneg (hu.unit ω).1 (hv.unit ω).1,
    (mul_le_of_le_one_right (hu.unit ω).1 (hv.unit ω).2).trans (hu.unit ω).2⟩⟩

namespace SamplingWeight

variable (h : SamplingWeight P f)
include h

theorem mul (hu : Retention U) : Integrable (fun ω => U ω * f ω) P :=
  h.finite.bdd_mul hu.measurable.aestronglyMeasurable (c := 1) (ae_of_all _ fun ω =>
    (Real.norm_of_nonneg (hu.unit ω).1).trans_le (hu.unit ω).2)

theorem mem (hu : Retention U) : weightedMean P U f ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (integral_nonneg fun ω => mul_nonneg (hu.unit ω).1 (h.nonneg ω)) h.pos.le,
    (div_le_one h.pos).mpr ?_⟩
  exact integral_mono (h.mul hu) h.finite fun ω =>
    mul_le_of_le_one_left (h.nonneg ω) (hu.unit ω).2

theorem compl (hu : Retention U) :
    weightedMean P (fun ω => 1 - U ω) f = 1 - weightedMean P U f := by
  simp only [weightedMean, sub_mul, one_mul]
  rw [integral_sub h.finite (h.mul hu), sub_div, div_self h.pos.ne']

theorem mono (hu : Retention U) (hv : Retention V) (he : ∀ ω, U ω ≤ V ω) :
    weightedMean P U f ≤ weightedMean P V f :=
  div_le_div_of_nonneg_right (integral_mono (h.mul hu) (h.mul hv)
    (fun ω => mul_le_mul_of_nonneg_right (he ω) (h.nonneg ω))) h.pos.le

end SamplingWeight

end Rati.Learning
