/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Sharing a sequence between countably many demands

At each time choose just one of countably many jobs. Each job has
a prescribed nonnegative weight at each time. All divergent totals
can be preserved simultaneously, even with different weights.
-/

public section
namespace Rati.Math

open Filter Set
open scoped Topology

/-- Use job `j` at all times after an arbitrary prefix. This does
not affect divergence. Requiring some finite partial sum to exceed
each fixed threshold is therefore open dense. -/
theorem divergent_schedule {I : Type*} [Nonempty I] [Countable I] [DecidableEq I]
    (w : I → ℕ → ℝ) (hw : ∀ j n, 0 ≤ w j n) :
    ∃ q : ℕ → I, ∀ j, ¬ Summable (w j) →
      ¬ Summable (fun i => if q i = j then w j i else 0) := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  let J := {j : I // ¬ Summable (w j)}
  let f (j : I) (q : ℕ → I) (i : ℕ) := if q i = j then w j i else 0
  have hf (j q i) : 0 ≤ f j q i := by
    unfold f
    split
    · exact hw _ _
    exact le_rfl
  let U (a : J × ℕ) := ⋃ n : ℕ, {q | (a.2 : ℝ) < ∑ i ∈ Finset.range n, f a.1.val q i}
  have ho (a) : IsOpen (U a) := by
    apply isOpen_iUnion
    intro n
    apply isOpen_lt continuous_const
    apply continuous_finsetSum
    intro i _
    exact (continuous_of_discreteTopology (f :=
      fun j => if j = a.1.val then w a.1.val i else 0)).comp (continuous_apply i)
  have hd (a) : Dense (U a) := by
    intro q
    let r (n i : ℕ) := if i < n then q i else a.1.val
    have hr : Tendsto r atTop (𝓝 q) := tendsto_pi_nhds.mpr fun i =>
      tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun n hn => (ite_eq_left hn).symm)
    apply mem_closure_of_tendsto hr
    refine Eventually.of_forall fun n => ?_
    have h : ¬ Summable (f a.1.val (r n)) := by
      intro hs
      apply a.1.property
      refine hs.congr_atTop ?_
      filter_upwards [eventually_ge_atTop n] with i hi
      simp [f, r, hi.not_gt]
    have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (hf _ _)).mp h
    exact mem_iUnion.mpr (ht.eventually (eventually_gt_atTop (a.2 : ℝ))).exists
  obtain ⟨q, hq⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨q, fun j hj hs => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (∑' i, f j q i)
  obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hq (⟨j, hj⟩, n))
  exact (not_lt_of_ge ((hs.sum_le_tsum (Finset.range m) (fun i _ => hf j q i)).trans hn)) hm

end Rati.Math
