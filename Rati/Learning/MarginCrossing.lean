/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Persistent decisions with positive margins

If costs cross a price infinitely often, either side could occur
only near indifference. Requiring both decisions at a positive
margin selects precisely the prices strictly between cluster costs.
-/

@[expose] public section
namespace Rati.Learning
open Filter Set
open scoped Topology

variable {Y : ℕ → ℝ} {a b c l u : ℝ}

def CrossesWithMargin (Y : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ ε > (0 : ℝ), (∃ᶠ n in atTop, Y n < c - ε) ∧ (∃ᶠ n in atTop, c + ε < Y n)

theorem crosses_of_clusters (ha : MapClusterPt a atTop Y) (hb : MapClusterPt b atTop Y)
    (hc : c ∈ Ioo a b) : CrossesWithMargin Y c := by
  obtain ⟨ε, hp, he⟩ := exists_between (lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2))
  have hl : a < c - ε := lt_sub_comm.mp (he.trans_le (min_le_left _ _))
  have hu : c + ε < b := lt_sub_iff_add_lt'.mp (he.trans_le (min_le_right _ _))
  exact ⟨ε, hp, ha.frequently (gt_mem_nhds hl), hb.frequently (lt_mem_nhds hu)⟩

theorem CrossesWithMargin.clusters (h : CrossesWithMargin Y c)
    (hy : ∀ n, Y n ∈ Icc l u) :
    ∃ a b, MapClusterPt a atTop Y ∧ MapClusterPt b atTop Y ∧ c ∈ Ioo a b := by
  obtain ⟨ε, hp, hlo, hhi⟩ := h
  obtain ⟨a, ha, hca⟩ :=
    (isCompact_Icc (a := l) (b := c - ε)).exists_mapClusterPt_of_frequently
      (f := Y) (hlo.mono fun n hn => ⟨(hy n).1, hn.le⟩)
  obtain ⟨b, hb, hcb⟩ :=
    (isCompact_Icc (a := c + ε) (b := u)).exists_mapClusterPt_of_frequently
      (f := Y) (hhi.mono fun n hn => ⟨hn.le, (hy n).2⟩)
  exact ⟨a, b, hca, hcb, ha.2.trans_lt (sub_lt_self _ hp),
    (lt_add_of_pos_right _ hp).trans_le hb.1⟩

theorem crosses_iff_between (hy : ∀ n, Y n ∈ Icc l u)
    (hc : ∀ x, MapClusterPt x atTop Y ↔ x ∈ Icc a b) :
    CrossesWithMargin Y c ↔ c ∈ Ioo a b := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy', hx', hy''⟩ := h.clusters hy
    exact ⟨((hc _).mp hx).1.trans_lt hx', hy''.trans_le ((hc _).mp hy').2⟩
  intro h
  have hab := (h.1.trans h.2).le
  exact crosses_of_clusters ((hc _).mpr (left_mem_Icc.mpr hab))
    ((hc _).mpr (right_mem_Icc.mpr hab)) h

theorem CrossesWithMargin.not_tendsto (h : CrossesWithMargin Y c) (a : ℝ) :
    ¬Tendsto Y atTop (𝓝 a) := by
  obtain ⟨ε, hp, hlo, hhi⟩ := h
  intro ht
  rcases le_total a c with ha | ha
  · have he := ht.eventually (gt_mem_nhds (ha.trans_lt (lt_add_of_pos_right _ hp)))
    exact hhi (he.mono fun _ hn => hn.not_gt)
  have he := ht.eventually (lt_mem_nhds ((sub_lt_self _ hp).trans_le ha))
  exact hlo (he.mono fun _ hn => hn.not_gt)

end Rati.Learning
