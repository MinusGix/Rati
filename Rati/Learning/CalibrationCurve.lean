/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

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

private theorem lower (h : CalibrationCurve L F f) (hy : y ≤ 1) (hε : 0 < ε) :
    ∃ a < y, ∀ᶠ i in L, ∀ x ≥ 0, a < f x → y - ε < F i x := by
  rcases lt_or_ge (y - ε) 0 with hp | hp
  · exact ⟨y - ε, sub_lt_self _ hε, Eventually.of_forall fun i _ hx _ =>
      hp.trans_le (h.unit i hx).1⟩
  obtain ⟨a, ha, ha'⟩ := exists_between (sub_lt_self y hε)
  obtain ⟨u, hu, he⟩ := h.onto a ⟨hp.trans_lt ha, ha'.trans_le hy⟩
  refine ⟨a, ha', ?_⟩
  filter_upwards [(h.pointwise u hu).eventually (lt_mem_nhds (ha.trans_eq he.symm))]
    with i hi x hx hax
  have hux : u ≤ x := le_of_not_gt fun e => hax.not_ge ((h.strict hx hu e).le.trans_eq he)
  exact hi.trans_le (h.mono i hu hx hux)

private theorem upper (h : CalibrationCurve L F f) (hy : 0 ≤ y) (hε : 0 < ε) :
    ∃ b > y, ∀ᶠ i in L, ∀ x ≥ 0, f x < b → F i x < y + ε := by
  rcases lt_or_ge 1 (y + ε) with hp | hp
  · exact ⟨y + ε, lt_add_of_pos_right _ hε, Eventually.of_forall fun i _ hx _ =>
      (h.unit i hx).2.trans_lt hp⟩
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_add_of_pos_right y hε)
  obtain ⟨u, hu, he⟩ := h.onto b ⟨hy.trans_lt hb, hb'.trans_le hp⟩
  refine ⟨b, hb, ?_⟩
  filter_upwards [(h.pointwise u hu).eventually (gt_mem_nhds (he.trans_lt hb'))]
    with i hi x hx hxb
  have hxu : x ≤ u := le_of_not_gt fun e => hxb.not_ge (he.symm.trans_le (h.strict hu hx e).le)
  exact (h.mono i hx hu hxu).trans_lt hi

theorem uniform (h : CalibrationCurve L F f) : TendstoUniformlyOn F f L (Ici 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  suffices hu : ∀ᶠ i in L, ∀ x ≥ 0, f x ∈ Icc 0 1 → dist (f x) (F i x) < ε from
    hu.mono fun i hi x hx => hi x hx (Ico_subset_Icc_self (h.range hx))
  refine isCompact_Icc.induction_on (p := fun s =>
    ∀ᶠ i in L, ∀ x ≥ 0, f x ∈ s → dist (f x) (F i x) < ε)
    (Eventually.of_forall fun _ _ _ he => he.elim) ?_ ?_ ?_
  · exact fun _ _ hst ht => ht.mono fun _ hi x hx he => hi x hx (hst he)
  · exact fun _ _ hs ht => (hs.and ht).mono fun _ hi x hx he =>
      he.elim (hi.1 x hx) (hi.2 x hx)
  intro y hy
  obtain ⟨a, ha, hl⟩ := h.lower hy.2 (half_pos hε)
  obtain ⟨b, hb, hu⟩ := h.upper hy.1 (half_pos hε)
  refine ⟨Ioo a b ∩ Metric.ball y (ε / 2),
    mem_nhdsWithin_of_mem_nhds (inter_mem (Ioo_mem_nhds ha hb)
      (Metric.ball_mem_nhds _ (half_pos hε))),
    ?_⟩
  filter_upwards [hl, hu] with i hli hui x hx he
  refine lt_of_le_of_lt (dist_triangle _ y _) ?_
  have hf : dist y (F i x) < ε / 2 := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hli x hx he.1.1, hui x hx he.1.2]
  exact (add_lt_add (Metric.mem_ball.mp he.2) hf).trans_eq (add_halves ε)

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
