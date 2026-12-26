/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelStop

/-!
# Both endpoints of the interval of strict savings
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

/-- For laws that never win we use the unmasked crossing as the
lower endpoint. Then the upper endpoint is at most this value. -/
def start (μ : Law U) (ν : Law V) := sInf (insert pivot.p (winning μ ν))

theorem Wins.above (h : Wins n μ ν) : threshold.p < n.p := by
  obtain ⟨z,ok,lt⟩ := h
  exact (helps_iff n).mp ((available_lower ok).trans_lt lt)

theorem start_floor (μ : Law U) (ν : Law V) :
    threshold.p ∈ lowerBounds (insert pivot.p (winning μ ν)) := by
  rintro p (rfl|⟨a,rfl,h⟩)
  · exact threshold_lt_pivot.le
  exact h.above.le

theorem start_mem (μ : Law U) (ν : Law V) :
    start μ ν ∈ Icc threshold.p pivot.p := by
  exact ⟨le_csInf ⟨_,mem_insert _ _⟩ (start_floor μ ν),
    csInf_le ⟨_,start_floor μ ν⟩ (mem_insert _ _)⟩

theorem Wins.after_start (h : Wins n μ ν) : start μ ν < n.p := by
  obtain ⟨a,b,hp,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((winning_open μ ν).mem_nhds (mem_winning.mpr h))
  obtain ⟨p,l,k⟩ := exists_between hp.1
  exact lt_of_le_of_lt (csInf_le ⟨_,start_floor μ ν⟩
    (mem_insert_of_mem _ (sub ⟨l,k.trans hp.2⟩))) k

theorem Wins.before_stop (h : Wins n μ ν) : n.p < (stop μ ν).p :=
  Parallel.before_stop.mpr ((rare_necessary h).trans_le (min_le_right _ _))

/-- Up to the unmasked crossing, only the lower endpoint matters. -/
theorem early_iff (lo : n.p ≤ pivot.p) : Wins n μ ν ↔ start μ ν < n.p := by
  refine ⟨Wins.after_start,fun a => ?_⟩
  obtain ⟨p,h,lt⟩ := exists_lt_of_csInf_lt
    (show (insert pivot.p (winning μ ν)).Nonempty from ⟨_,mem_insert _ _⟩) a
  rcases h with rfl|⟨k,rfl,h⟩
  · exact (lt.not_ge lo).elim
  exact h.up lt.le lo

/-- Both endpoints are strict. The interval notation also works when
the mask alphabets are too coarse for a saving at any noise. -/
theorem interval_iff : Wins n μ ν ↔ n.p ∈ Ioo (start μ ν) (stop μ ν).p := by
  refine ⟨fun h => ⟨h.after_start,h.before_stop⟩,?_⟩
  rintro ⟨a,b⟩
  rcases le_total pivot.p n.p with hi|lo
  · exact (high_iff hi).mpr (before_stop.mp b)
  exact (early_iff lo).mpr a

theorem winning_eq (μ : Law U) (ν : Law V) : winning μ ν = Ioo (start μ ν) (stop μ ν).p := by
  ext p
  constructor
  · rintro ⟨k,rfl,h⟩
    exact interval_iff.mp h
  intro h
  let k : Noise := ⟨p,(threshold.pos.trans_le (start_mem μ ν).1).trans h.1,
    h.2.trans (stop μ ν).small⟩
  exact ⟨k,rfl,interval_iff.mpr h⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
