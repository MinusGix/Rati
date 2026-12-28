/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Maximum values and near optimizers under uniform convergence

Only one strict upper level of the limiting objective needs to
be contained in a compact set. The finite objectives can be
discontinuous and their suprema need not be attained.
-/

noncomputable section
namespace Rati.Learning
open Filter Set
open scoped Topology

variable {ι E : Type*} {F : ι → E → ℝ} {f : E → ℝ} {L : Filter ι} {x : E}

theorem optimum_value (hu : TendstoUniformly F f L) (hx : ∀ y, f y ≤ f x) :
    Tendsto (fun i => ⨆ y, F i y) L (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hu _ (half_pos hε)] with i hi
  have hb (y) : F i y ≤ f x + ε / 2 := by
    have h := hi y
    rw [Real.dist_eq, abs_lt] at h
    linarith only [h, hx y]
  have hl := le_ciSup (f := F i) (show BddAbove (range (F i)) from
    ⟨_, forall_mem_range.mpr hb⟩) x
  have ht : (⨆ y, F i y) ≤ f x + ε / 2 := by
    let _ : Nonempty E := ⟨x⟩
    exact ciSup_le hb
  have hh := hi x
  rw [Real.dist_eq, abs_lt] at hh ⊢
  constructor <;> linarith only [hh, ht, hl, hε]

variable [TopologicalSpace E]

theorem optimum_limit_iff (hu : TendstoUniformly F f L) (hf : Continuous f)
    (hx : ∀ y, y ≠ x → f y < f x) {K : Set E} (hk : IsCompact K)
    {a : ℝ} (ha : a < f x) (hb : ∀ y, a < f y → y ∈ K) (s : ι → E) :
    Tendsto (fun i => F i (s i)) L (𝓝 (f x)) ↔ Tendsto s L (𝓝 x) := by
  refine ⟨fun hs => ?_, hu.tendsto_comp hf.continuousAt⟩
  have hl : Tendsto (fun i => f (s i)) L (𝓝 (f x)) := by
    have he : Tendsto (fun i => f (s i) - F i (s i)) L (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformly_iff.mp hu _ hε] with i hi
      simpa only [Real.dist_eq, sub_zero] using hi (s i)
    simpa only [sub_add_cancel, zero_add] using he.add hs
  refine hk.tendsto_nhds_of_unique_mapClusterPt
    ((hl.eventually (lt_mem_nhds ha)).mono fun i hi => hb _ hi) ?_
  intro y _ hy
  by_contra hn
  obtain ⟨b, hyb, hbx⟩ := exists_between (hx y hn)
  have h₁ := hy.frequently ((hf.tendsto y).eventually (gt_mem_nhds hyb))
  obtain ⟨_, hi, hi'⟩ := (h₁.and_eventually (hl.eventually (lt_mem_nhds hbx))).exists
  exact hi.not_ge hi'.le

end Rati.Learning
