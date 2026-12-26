/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelStrict

/-!
# A finite test for the lower endpoint of the saving interval
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

private def closedTest (μ : Law U) (ν : Law V) :=
  {pivot.p} ∪ {p | ∃ c : {t : Code U V // Partial μ ν t}, curve μ ν c.val p ≤ binEntropy p}

private theorem closed_test (μ : Law U) (ν : Law V) : IsClosed (closedTest μ ν) := by
  rw [closedTest,Set.ofPred_exists]
  exact isClosed_singleton.union (isClosed_iUnion_of_finite fun c =>
    isClosed_le (continuous_curve μ ν c.val) binEntropy_continuous)

private theorem start_test (μ : Law U) (ν : Law V) : start μ ν ∈ closedTest μ ν := by
  refine closure_minimal (s := insert pivot.p (winning μ ν)) ?_ (closed_test μ ν)
    (csInf_mem_closure ⟨_,mem_insert _ _⟩ ⟨_,start_floor μ ν⟩)
  rintro _ (rfl|⟨k,rfl,h⟩)
  · exact .inl rfl
  obtain ⟨c,a,b⟩ := h.competes
  exact .inr ⟨⟨c,a⟩,(curve_eq μ ν c k).trans_le b⟩

/-- At every noise strictly below the unmasked switch, a finite
nonstrict test distinguishes the lower endpoint from its left side. -/
theorem competes_iff (lo : n.p < pivot.p) :
    Competes n μ ν ↔ start μ ν ≤ n.p := by
  constructor
  · intro h
    by_contra! lt
    obtain ⟨p,u,v⟩ := exists_between lt
    let k : Noise := ⟨p,n.pos.trans u,(v.trans_le (start_mem μ ν).2).trans pivot.small⟩
    have w : Wins k μ ν := by
      rw [Wins,plain_bit (show k.p ≤ pivot.p from v.le.trans (start_mem μ ν).2)]
      exact h.improves u
    exact v.not_ge w.after_start.le
  intro le
  rcases le.eq_or_lt with e|h
  · have t := start_test μ ν
    rw [e] at t
    obtain ⟨c,a⟩ := t.resolve_left (show n.p ∉ ({pivot.p} : Set ℝ) from lo.ne)
    exact ⟨c.val,c.property,(curve_eq μ ν c.val n).symm.trans_le a⟩
  exact ((early_iff lo.le).mpr h).competes

/-- Ties of partial messages, with no strict saving, locate the
lower endpoint uniquely. A whole-bit code always ties below it. -/
theorem start_iff (lo : n.p < pivot.p) :
    n.p = start μ ν ↔ Competes n μ ν ∧ ¬ Wins n μ ν := by
  rw [competes_iff lo,early_iff lo.le,not_lt,and_comm,← le_antisymm_iff]

end Rati.Condensation.NoisyParity.Masks.Parallel
