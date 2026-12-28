/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.QuantileCurve

/-! # Recovering a scale from a monotone probability curve

Use compactness of the probability interval. Uniformity extends
over the full noncompact input range, even if the finite-sample
curves have jumps. Inversion includes both endpoints.
-/

noncomputable section
namespace Rati.Learning
open Filter Set
open scoped Topology

variable {ι : Type*}

structure CalibrationCurve (L : Filter ι) (F : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  mono : ∀ i, MonotoneOn (F i) (Ici 0)
  unit : ∀ i, MapsTo (F i) (Ici 0) (Icc 0 1)
  pointwise : ∀ x ≥ 0, Tendsto (fun i => F i x) L (𝓝 (f x))
  strict : StrictMonoOn f (Ici 0)
  range : MapsTo f (Ici 0) (Ico 0 1)
  onto : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ x ≥ 0, f x = y

namespace CalibrationCurve

variable {L : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {y ε : ℝ}

theorem quantiles (h : CalibrationCurve L F f) : QuantileCurve L F f (Ici 0) := by
  refine ⟨Eventually.of_forall fun i => ⟨h.mono i, h.unit i⟩, h.strict.monotoneOn,
    fun _ hx => Ico_subset_Icc_self (h.range hx), fun y hy => ?_⟩
  obtain ⟨x, hx, he⟩ := h.onto y hy
  exact ⟨x, hx, he, h.pointwise x hx⟩

theorem uniform (h : CalibrationCurve L F f) : TendstoUniformlyOn F f L (Ici 0) :=
  h.quantiles.uniform

variable {s : ι → ℝ} {x : ℝ}

private theorem above_input (h : CalibrationCurve L F f) (hs : ∀ᶠ i in L, 0 ≤ s i)
    (he : Tendsto (fun i => F i (s i)) L (𝓝 y)) (hx : 0 ≤ x) (hy : f x < y) :
    ∀ᶠ i in L, x < s i := by
  obtain ⟨a, ha, ha'⟩ := exists_between hy
  filter_upwards [hs, he.eventually (lt_mem_nhds ha'),
    (h.pointwise x hx).eventually (gt_mem_nhds ha)] with i hi hl hu
  exact lt_of_not_ge fun hn => (hu.trans hl).not_ge (h.mono i hi hx hn)

theorem finite_iff (h : CalibrationCurve L F f) (hs : ∀ᶠ i in L, 0 ≤ s i) (hx : 0 ≤ x) :
    Tendsto (fun i => F i (s i)) L (𝓝 (f x)) ↔ Tendsto s L (𝓝 x) := by
  constructor
  · intro he
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases lt_or_ge a 0 with hl | hl
      · exact hs.mono fun _ hi => hl.trans_le hi
      exact h.above_input hs he hl (h.strict hl hx ha)
    have hb' := hx.trans hb.le
    obtain ⟨y, hy, hy'⟩ := exists_between (h.strict hx hb' hb)
    filter_upwards [hs, he.eventually (gt_mem_nhds hy),
      (h.pointwise b hb').eventually (lt_mem_nhds hy')] with i hi hl hu
    exact lt_of_not_ge fun hn => (hl.trans hu).not_ge (h.mono i hb' hi hn)
  intro he
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with hl | hl
    · exact hs.mono fun i hi => hl.trans_le (h.unit i hi).1
    obtain ⟨y, hy, hy'⟩ := exists_between ha
    obtain ⟨u, hu, hu'⟩ := h.onto y ⟨hl.trans_lt hy, hy'.trans (h.range hx).2⟩
    have hux : u < x := lt_of_not_ge fun hn =>
      hy'.not_ge ((h.strict.monotoneOn hx hu hn).trans_eq hu')
    filter_upwards [he.eventually (lt_mem_nhds hux),
      (h.pointwise u hu).eventually (lt_mem_nhds (hy.trans_eq hu'.symm))] with i hi hi'
    exact hi'.trans_le (h.mono i hu (hu.trans hi.le) hi.le)
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hb (h.range hx).2)
  obtain ⟨u, hu, hu'⟩ := h.onto y ⟨(h.range hx).1.trans_lt hy, (lt_min_iff.mp hy').2⟩
  have hxu : x < u := lt_of_not_ge fun hn =>
    hy.not_ge (hu'.symm.trans_le (h.strict.monotoneOn hu hx hn))
  filter_upwards [hs, he.eventually (gt_mem_nhds hxu),
    (h.pointwise u hu).eventually (gt_mem_nhds (hu'.trans_lt (lt_min_iff.mp hy').1))]
    with i hi hl hu'
  exact (h.mono i hi hu hl.le).trans_lt hu'

theorem one_iff (h : CalibrationCurve L F f) (hs : ∀ᶠ i in L, 0 ≤ s i) :
    Tendsto (fun i => F i (s i)) L (𝓝 1) ↔ Tendsto s L atTop := by
  constructor
  · intro he
    refine tendsto_atTop.mpr fun x => ?_
    rcases le_total x 0 with hx | hx
    · exact hs.mono fun _ hi => hx.trans hi
    exact (h.above_input hs he hx (h.range hx).2).mono fun _ hi => hi.le
  intro he
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb =>
    hs.mono fun i hi => (h.unit i hi).2.trans_lt hb⟩
  obtain ⟨y, hy, hy'⟩ := exists_between (max_lt ha zero_lt_one)
  obtain ⟨u, hu, hu'⟩ := h.onto y ⟨(max_lt_iff.mp hy).2, hy'⟩
  filter_upwards [he.eventually (eventually_ge_atTop u),
    (h.pointwise u hu).eventually (lt_mem_nhds ((max_lt_iff.mp hy).1.trans_eq hu'.symm))]
    with i hi hi'
  exact hi'.trans_le (h.mono i hu (hu.trans hi) hi)

end CalibrationCurve
end Rati.Learning
