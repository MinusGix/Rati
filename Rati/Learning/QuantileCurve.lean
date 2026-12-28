/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Uniformity from one consistent threshold at each probability

The limiting curve may have flat regions and attain both endpoints.
A monotone approximation need only be valid eventually, and pointwise
convergence at one input for each interior probability suffices.
-/

noncomputable section
namespace Rati.Learning
open Filter Set
open scoped Topology

variable {ι α : Type*} [LinearOrder α]

structure QuantileCurve (L : Filter ι) (F : ι → α → ℝ) (f : α → ℝ) (S : Set α) : Prop where
  approx : ∀ᶠ i in L, MonotoneOn (F i) S ∧ MapsTo (F i) S (Icc 0 1)
  limit : MonotoneOn f S
  range : MapsTo f S (Icc 0 1)
  quantile : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ x ∈ S, f x = y ∧ Tendsto (fun i => F i x) L (𝓝 (f x))

namespace QuantileCurve

variable {L : Filter ι} {F : ι → α → ℝ} {f : α → ℝ} {S : Set α} {y ε : ℝ}

private theorem lower (h : QuantileCurve L F f S) (hy : y ≤ 1) (hε : 0 < ε) :
    ∃ a < y, ∀ᶠ i in L, ∀ x ∈ S, a < f x → y - ε < F i x := by
  rcases lt_or_ge (y - ε) 0 with hp | hp
  · exact ⟨y - ε, sub_lt_self _ hε, h.approx.mono fun _ hi _ hx _ =>
      hp.trans_le (hi.2 hx).1⟩
  obtain ⟨a, ha, ha'⟩ := exists_between (sub_lt_self y hε)
  obtain ⟨u, hu, he, ht⟩ := h.quantile a ⟨hp.trans_lt ha, ha'.trans_le hy⟩
  refine ⟨a, ha', ?_⟩
  filter_upwards [h.approx, ht.eventually (lt_mem_nhds (ha.trans_eq he.symm))]
    with i hm hi x hx hax
  have hux : u ≤ x := le_of_not_gt fun e => hax.not_ge ((h.limit hx hu e.le).trans_eq he)
  exact hi.trans_le (hm.1 hu hx hux)

private theorem upper (h : QuantileCurve L F f S) (hy : 0 ≤ y) (hε : 0 < ε) :
    ∃ b > y, ∀ᶠ i in L, ∀ x ∈ S, f x < b → F i x < y + ε := by
  rcases lt_or_ge 1 (y + ε) with hp | hp
  · exact ⟨y + ε, lt_add_of_pos_right _ hε, h.approx.mono fun _ hi _ hx _ =>
      (hi.2 hx).2.trans_lt hp⟩
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_add_of_pos_right y hε)
  obtain ⟨u, hu, he, ht⟩ := h.quantile b ⟨hy.trans_lt hb, hb'.trans_le hp⟩
  refine ⟨b, hb, ?_⟩
  filter_upwards [h.approx, ht.eventually (gt_mem_nhds (he.trans_lt hb'))]
    with i hm hi x hx hxb
  have hxu : x ≤ u := le_of_not_gt fun e => hxb.not_ge (he.symm.trans_le (h.limit hu hx e.le))
  exact (hm.1 hx hu hxu).trans_lt hi

theorem uniform (h : QuantileCurve L F f S) : TendstoUniformlyOn F f L S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  suffices hu : ∀ᶠ i in L, ∀ x ∈ S, f x ∈ Icc 0 1 → dist (f x) (F i x) < ε from
    hu.mono fun i hi x hx => hi x hx (h.range hx)
  refine isCompact_Icc.induction_on (p := fun s =>
    ∀ᶠ i in L, ∀ x ∈ S, f x ∈ s → dist (f x) (F i x) < ε)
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

end QuantileCurve
end Rati.Learning
