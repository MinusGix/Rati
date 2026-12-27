/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneWindow
import Rati.Condensation.ParityParallelStart

/-!
# Which fixed masks have the earliest possible one-sender onset?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable {U V : Type} [Fintype U] [Fintype V]
  {μ : Law U} {ν : Law V} {n : Noise}

private theorem at_start (e : start μ (uniform Unit) = switchNoise.p) :
    Weak.HasEvent μ (mark switchNoise) := by
  classical
  obtain ⟨c,part,b⟩ := (competes_iff order.2).mpr e.le
  have silent := (bit_or_silent (uniform Unit) c.2).resolve_left (fun h => part (.inr h))
  have a : Function.FactorsThrough (Parallel.send c.1 c.2) Prod.fst :=
    fun _ _ k => Prod.ext (congrArg c.1 k) (silent _ _)
  have l : Axis.cost switchNoise (Axis.ofMask μ) (Axis.ofMask (uniform Unit))
      (Parallel.send c.1 c.2) ≤ Interactive.price switchNoise 1 := by
    rw [before le_rfl]
    exact b
  obtain ⟨q,p,t⟩ := classify_left a l
  rcases p with ⟨_,rfl⟩|⟨_,rfl⟩
  · obtain ⟨u,k,same⟩ := t
    refine (part (.inl ?_)).elim
    intro i j
    have z := same (i,(false,())) (j,(false,()))
    simpa only [Parallel.send,Prod.mk.injEq,and_true] using z.trans (k.bit _ i j)
  exact t.event

/-- One fixed event at the critical width wins all the way
to the unmasked switch, including that endpoint. -/
theorem sample_wins (h : Weak.HasEvent μ (mark switchNoise)) (up : switchNoise.p < n.p)
    (lo : n.p ≤ pivot.p) : Wins n μ (uniform Unit) := by
  have small : mark switchNoise ∈ Icc (0 : ℝ) (1/2) :=
    ⟨(mark_mem _).1.le,by linarith only [mark_cap]⟩
  have g := Parallel.spread small up
  have j := joint_noise up.le small (show (0:ℝ) ∈ Icc 0 (1/2) by norm_num)
  rw [marked,switch_eq] at j
  rw [Parallel.Wins,Beats,plain_bit lo]
  refine ⟨_,marks n h (Weak.HasEvent.empty _),?_⟩
  rw [cost_eq n (Ioo_subset_Icc_self (mark_mem _)),cost]
  exact max_lt (by linarith only [g,switch_eq]) (j.trans_lt (flip_lt up))

private theorem sharp (h : Weak.HasEvent μ (mark switchNoise)) :
    start μ (uniform Unit) ≤ switchNoise.p := by
  by_contra! l
  obtain ⟨p,a,b⟩ := exists_between l
  have z := b.le.trans (start_mem μ (uniform Unit)).2
  let k : Noise := ⟨p,switchNoise.pos.trans a,z.trans_lt pivot.small⟩
  exact b.not_ge (sample_wins (n := k) h a z).after_start.le

/-- A prescribed pair of private laws has the free-law onset
exactly when one of them can supply the critical event. -/
theorem first_iff :
    firstNoise μ ν = switchNoise.p ↔
      Weak.HasEvent μ (mark switchNoise) ∨ Weak.HasEvent ν (mark switchNoise) := by
  have l := (range μ ν).1
  constructor
  · intro e
    rcases min_choice (start μ (uniform Unit)) (start ν (uniform Unit)) with a|a
    · exact .inl (at_start (a.symm.trans e))
    exact .inr (at_start (a.symm.trans e))
  rintro (h|h)
  · exact ((min_le_left _ _).trans (sharp h)).antisymm l
  exact ((min_le_right _ _).trans (sharp h)).antisymm l

/-- Even laws which can approach the earliest one-sender onset
leave the entire interval after the separate onset and through the
one-sender switch unavailable to a single message. -/
theorem later_than_separate (μ : Law U) (ν : Law V) :
    Parallel.threshold.p < firstNoise μ ν :=
  (Dialogue.threshold_lt_switch.trans order.1).trans_le (range μ ν).1

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
