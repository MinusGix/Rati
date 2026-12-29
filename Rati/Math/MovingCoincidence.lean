/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Basic

/-! # Moving coincidences in a Baire space

Pointwise convergence alone cannot normally control evaluation at
a sequence of moving arguments. Exact coincidences at every fixed
parameter give a useful exception when both limits are continuous.
-/

public section
namespace Rati.Math

open Filter Set
open scoped Topology

/-- If the nth observation at x frequently agrees with a second
observation at points approaching x, the two continuous pointwise
limits agree everywhere. Only the second sequence needs continuity. -/
theorem moving_coincidence {X D : Type*} [TopologicalSpace X] [BaireSpace X] [MetricSpace D]
    {f g : X → D} {u v : ℕ → X → D} (hf : Continuous f) (hg : Continuous g)
    (hv : ∀ i, Continuous (v i))
    (hu' : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (hv' : ∀ x, Tendsto (fun i => v i x) atTop (𝓝 (g x)))
    (h : ∀ x, ∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧ ∃ᶠ i in atTop, u i x = v i (y i)) :
    f = g := by
  funext x
  by_contra hx
  let ε := dist (f x) (g x) / 2
  have he : 0 < ε := half_pos (dist_pos.mpr hx)
  let C := fun n : ℕ => ⋂ i ≥ n, {z | dist (v i z) (g z) ≤ ε}
  have hc (n) : IsClosed (C n) :=
    isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le ((hv i).dist hg) continuous_const
  have hu : ⋃ n, C n = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (hv' z) ε he)
    exact mem_iUnion.mpr ⟨n, mem_iInter₂.mpr fun i hi => (hn i hi).le⟩
  have hd := dense_iUnion_interior_of_closed hc hu
  have hs : ⋃ n, interior (C n) ⊆ {z | dist (f z) (g z) ≤ ε} := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    obtain ⟨y, hy, hh⟩ := h z
    have ht := hy.eventually (mem_interior_iff_mem_nhds.mp hn)
    apply le_of_tendsto_of_frequently ((hu' z).dist ((hg.tendsto z).comp hy))
    refine (hh.and_eventually (ht.and (eventually_ge_atTop n))).mono ?_
    rintro i ⟨hi, hi', hin⟩
    rw [hi]
    exact mem_iInter₂.mp hi' i hin
  have hl : dist (f x) (g x) ≤ ε :=
    closure_minimal hs (isClosed_le (hf.dist hg) continuous_const) (hd x)
  exact (half_lt_self (dist_pos.mpr hx)).not_ge hl

end Rati.Math
