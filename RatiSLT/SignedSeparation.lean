/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignedSamples

/-! # An immediate reward comparison distinguishes different sign assignments

Once magnitudes agree, two different priors must differ on an
ordinary positive tail. A single rational price then produces
strictly opposite preferences throughout a range of nearby signals.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω Ω' : Type*} {H K : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {Y : RationalSignal → ℕ → Ω' → Bool}
  {ω : Ω} {η : Ω'}
variable {g : ℝ → ℝ}

/-- Prices run from 1 down to −1 as the unit-interval quote increases. -/
def signedPrice (p : RationalSignal) := 1 - 2 * signalValue p

theorem signed_quote (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hab : a < b) : ∃ p, a < signedPrice p ∧ signedPrice p < b := by
  obtain ⟨p, hl, hu⟩ := initial_query
    (show (1 - b) / 2 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith only [hb.2], by linarith only [hb.1]⟩)
    (show (1 - a) / 2 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith only [ha.2], by linarith only [ha.1]⟩) (by linarith only [hab])
  refine ⟨p, ?_, ?_⟩ <;> unfold signedPrice <;> linarith only [hl, hu]

def PreferenceGap (H : RationalSignal → ProbePlan) (X : RationalSignal → ℕ → Ω → Bool)
    (ω : Ω) (μ : Measure ℝ) (K : RationalSignal → ProbePlan)
    (Y : RationalSignal → ℕ → Ω' → Bool) (η : Ω') (ν : Measure ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧ ∃ p, ∀ q, signalValue q ∈ Ioo a b →
    ∀ᶠ n in atTop, (H q).latentReport (X q) ω μ id n < signedPrice p ∧
      signedPrice p < (K q).latentReport (Y q) η ν id n

namespace NormalRows
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hx : NormalRows H X ω) (hy : NormalRows K Y η)
include hx hy

theorem gap (hm : μ ProductModel.unitInterval ≠ 0) (hr : 0 < r)
    (ho : 0 < outerMass μ r) (hn : 0 < outerMass ν r)
    (he : report μ r id 0 < report ν r id 0) : PreferenceGap H X ω μ K Y η ν := by
  have hp := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨p, hl, hu⟩ := signed_quote
    (report_between hr ho hp (by fun_prop) (reward_bound μ))
    (report_between hr hn hp (by fun_prop) (reward_bound ν)) he
  obtain ⟨a, ha, h₁⟩ := hx.near_signed hr ho (sub_pos.mpr hl)
  obtain ⟨b, hb, h₂⟩ := hy.near_signed hr hn (sub_pos.mpr hu)
  have htop := ((outer_radius_iff hm hr).mp ho).trans_le (priorRadius_mem hm).2
  refine ⟨r, min 1 (min a b), hr, lt_min htop (lt_min ha hb),
    min_le_left _ _, p, fun q hq => ?_⟩
  obtain ⟨hl', hu'⟩ := lt_min_iff.mp (hq.2.trans_le (min_le_right _ _))
  filter_upwards [h₁ q ⟨hq.1, hl'⟩, h₂ q ⟨hq.1, hu'⟩] with n hn hm
  exact ⟨by linarith only [(abs_lt.mp hn).2], by linarith only [(abs_lt.mp hm).1]⟩

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem signed_separation [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : μ ProductModel.unitInterval = 1) (hn : ν ProductModel.unitInterval = 1)
    (he : magnitudeLaw μ = magnitudeLaw ν) (hd : μ ≠ ν) :
    PreferenceGap H X ω μ K Y η ν ∨ PreferenceGap K Y η ν H X ω μ := by
  by_contra hh
  apply hd
  refine reward_law_eq hm hn he fun r hr ho => ?_
  have hv : 0 < outerMass ν r := by
    rwa [outerMass_integral, magnitudeTail, ← he, ← magnitudeTail, ← outerMass_integral]
  rcases lt_trichotomy (report μ r id 0) (report ν r id 0) with hl | h | hu
  · exact (hh (Or.inl (hx.gap hy (hm.trans_ne one_ne_zero) hr ho hv hl))).elim
  · exact h
  exact (hh (Or.inr (hy.gap hx (hn.trans_ne one_ne_zero) hr hv ho hu))).elim

end NormalRows
end Rati.SLT.DiscountProbe.ProbePlan
