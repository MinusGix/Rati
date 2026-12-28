/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionBudget
import Rati.Learning.ShiftedHarmonic

/-! # Comparing selected means and averages of fractions

For selection probabilities in [H/(a+H), 1], how large a cap a
allows the selected mean to drop below the shifted harmonic mean?
A single threshold, computed at shift zero, works at every positive
shift. The evidence H can depend arbitrarily on the loss V.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Set Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V : Ω → ℝ} {a x : ℝ}

def crossing (P : Measure Ω) (H V : Ω → ℝ) (x : ℝ) :=
  max 0 (Function.invFun (fun a => lowerMean P H V (max 0 a)) (shiftedHarmonic P V x))

structure Comparison (P : Measure Ω) (H V : Ω → ℝ) : Prop extends Model P H V where
  floor : ∃ b > (0 : ℝ), ∀ ω, b ≤ V ω
  varying : ∀ r, ¬ V =ᵐ[P] fun _ => r

namespace Comparison

variable (m : Comparison P H V)
include m

omit [IsProbabilityMeasure P] in
theorem report : PositiveReport P V := ⟨m.loss_meas, m.loss, m.floor⟩

theorem decreasing : StrictAntiOn (lowerMean P H V) (Ici 0) := by
  refine m.toModel.strict fun hu => m.varying (∫ ω, V ω ∂P) ?_
  apply (integral_eq_iff_of_ae_le m.loss (integrable_const _) hu).mp
  rw [integral_const, probReal_univ, one_smul]

theorem eq (hx : 0 ≤ x) :
    lowerMean P H V (crossing P H V x) = shiftedHarmonic P V x := by
  have h := m.report
  have hn := balance_zero_neg m.loss (h.below m.varying hx)
  obtain ⟨b, hb, hu⟩ := ((eventually_ge_atTop 0).and
    ((m.toModel.balance_top _).eventually (gt_mem_nhds hn))).exists
  have hl := (m.toModel.problem hb).minimum_lt.mpr hu
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' hb
    (m.toModel.continuous.mono Icc_subset_Ici_self)
    (show shiftedHarmonic P V x ∈ Icc (lowerMean P H V b) (lowerMean P H V 0) from
      ⟨hl.le, (h.lt_mean m.varying hx).le.trans_eq m.toModel.zero.symm⟩)
  exact Function.invFun_eq (f := fun a => lowerMean P H V (max 0 a))
    ⟨a, by rwa [max_eq_right ha.1]⟩

theorem pos (hx : 0 ≤ x) : 0 < crossing P H V x := by
  have h : 0 ≤ crossing P H V x := le_max_left _ _
  apply (m.decreasing.lt_iff_gt h self_mem_Ici).mp
  rw [m.eq hx, m.toModel.zero]
  exact m.report.lt_mean m.varying hx

theorem lt_iff (hx : 0 ≤ x) (ha : 0 ≤ a) :
    lowerMean P H V a < shiftedHarmonic P V x ↔ crossing P H V x < a := by
  rw [← m.eq hx]
  exact m.decreasing.lt_iff_gt ha (m.pos hx).le

theorem gt_iff (hx : 0 ≤ x) (ha : 0 ≤ a) :
    shiftedHarmonic P V x < lowerMean P H V a ↔ a < crossing P H V x := by
  rw [← m.eq hx]
  exact m.decreasing.lt_iff_gt (m.pos hx).le ha

theorem strict : StrictAntiOn (crossing P H V) (Ici 0) := by
  intro x hx y hy hxy
  apply (m.lt_iff hy (m.pos hx).le).mp
  rw [m.eq hx]
  exact m.report.strict m.varying hx hy hxy

theorem continuous : ContinuousOn (crossing P H V) (Ici 0) := by
  intro x hx
  have ht : Tendsto (shiftedHarmonic P V) (𝓝[Ici 0] x) (𝓝 (shiftedHarmonic P V x)) :=
    m.report.continuous x hx
  have he : ∀ᶠ y in 𝓝[Ici 0] x, 0 ≤ y := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_cases hp : 0 ≤ a
    · filter_upwards [he, ht.eventually (gt_mem_nhds ((m.gt_iff hx hp).mpr ha))] with y hy h
      exact (m.gt_iff hy hp).mp h
    filter_upwards [he] with y hy
    exact (lt_of_not_ge hp).trans (m.pos hy)
  have hp := (m.pos hx).le.trans hb.le
  filter_upwards [he, ht.eventually (lt_mem_nhds ((m.lt_iff hx hp).mpr hb))] with y hy h
  exact (m.lt_iff hy hp).mp h

theorem top : Tendsto (crossing P H V) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact ha.trans (m.pos hx)
  have hl := (m.decreasing self_mem_Ici hb.le hb).trans_eq m.toModel.zero
  filter_upwards [eventually_ge_atTop 0, m.report.limit.eventually (lt_mem_nhds hl)] with x hx h
  exact (m.lt_iff hx hb.le).mp h

theorem universal (ha : 0 ≤ a) :
    (∀ x > 0, lowerMean P H V a < shiftedHarmonic P V x) ↔ crossing P H V 0 ≤ a := by
  constructor
  · intro h
    refine le_of_tendsto ((m.continuous 0 self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ((m.lt_iff (le_of_lt hx) ha).mp (h x hx)).le
  intro h x hx
  exact (m.lt_iff hx.le ha).mpr ((m.strict self_mem_Ici hx.le hx).trans_le h)


/-- An exact test for all shifts at once, including suboptimal rules. -/
theorem all_shifts {u : ℝ} (hu : 0 < u) :
    (∀ x > 0, (∫ ω, x / (V ω + x) ∂P) < x / (u + x)) ↔
      u ≤ shiftedHarmonic P V 0 := by
  have h (x : ℝ) (hx : 0 < x) :
      (∫ ω, x / (V ω + x) ∂P) < x / (u + x) ↔ u < shiftedHarmonic P V x := by
    have hp := m.report.shifted_pos hx.le
    rw [PositiveReport.fraction_mean, div_lt_div_iff₀ (by positivity) (by positivity),
      mul_lt_mul_iff_right₀ hx, add_lt_add_iff_right]
  constructor
  · intro hh
    refine ge_of_tendsto ((m.report.continuous 0 self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ((h x hx).mp (hh x hx)).le
  intro hh x hx
  exact (h x hx).mpr (hh.trans_lt (m.report.strict m.varying self_mem_Ici hx.le hx))

theorem weighted_pos {U : Ω → ℝ} (ha : 0 ≤ a) (hm : Measurable U)
    (hu : ∀ ω, U ω ∈ Icc (floorShare H a ω) 1) : 0 < weightedMean P V U := by
  obtain ⟨b, hb, hv⟩ := m.floor
  have h := m.toModel.problem ha
  exact hb.trans_le ((h.bound hv).trans (h.lower hm hu))

/-- At the least universal cap, every successful selector is forced
away from ties at the harmonic mean. -/
theorem boundary {U : Ω → ℝ} (hm : Measurable U)
    (hu : ∀ ω, U ω ∈ Icc (floorShare H (crossing P H V 0) ω) 1) :
    (∀ x > 0, (∫ ω, x / (V ω + x) ∂P) < x / (weightedMean P V U + x)) ↔
      ∀ᵐ ω ∂P, V ω ≠ shiftedHarmonic P V 0 →
        U ω = cutoff (shiftedHarmonic P V 0) (floorShare H (crossing P H V 0) ω) (V ω) := by
  have ha := (m.pos (x := 0) le_rfl).le
  have h := m.toModel.problem ha
  rw [m.all_shifts (m.weighted_pos ha hm hu), ← m.eq le_rfl]
  refine Iff.trans ?_ (h.optimal_iff hm hu)
  exact ⟨fun hl => le_antisymm hl (h.lower hm hu), Eq.le⟩

end Comparison
end Rati.Learning.Selection
