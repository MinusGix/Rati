/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEffectiveMoving

/-!
# Controlling shrinkage through a publication window

The reading for round `k` is published until the end of round `k+1`.
A bound from one round end to the next, after a computable wait for each
finite prefix, also controls the entire interval from the first reading
to the last publication. Two adjacent windows suffice.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {W : WorldStream (ℕ → ℚ)} {P Q : Market ℕ ℚ} {q : Portfolio ℕ ℚ}
  {m n k i j : ℕ} {block wait : ℕ → ℕ} {C d : ℚ}

/-- Final date of round `k`. The quote from that round first appears the next day. -/
def roundEnd (k : ℕ) := (k + 1) ^ 2 - 1

theorem roundEnd_succ (k : ℕ) : roundEnd k + 1 = (k + 1) ^ 2 :=
  Nat.sub_add_cancel ((Nat.succ_pos k).trans_le (rounds.id_le (k + 1)))

theorem start_le_end (k : ℕ) : k ^ 2 ≤ roundEnd k := by
  have : k ^ 2 < (k + 1) ^ 2 := rounds (Nat.lt_succ_self k)
  unfold roundEnd
  omega

theorem roundEnd_strict : StrictMono roundEnd := by
  intro i j h
  apply Nat.lt_of_succ_lt_succ
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, roundEnd_succ, roundEnd_succ]
  exact rounds (Nat.succ_lt_succ h)

theorem last_roundEnd (k : ℕ) : last (roundEnd (k + 1)) = k := by
  let i := roundEnd (k + 1)
  have lower : k + 1 ≤ Nat.sqrt i := by
    have h := start_le_end (k + 1)
    rw [pow_two] at h
    exact (Nat.sqrt_eq (k + 1)).symm.trans_le (Nat.sqrt_le_sqrt h)
  have upper : Nat.sqrt i < k + 1 + 1 := by
    apply rounds.lt_iff_lt.mp
    rw [pow_two, ← roundEnd_succ]
    exact Nat.lt_succ_of_le (Nat.sqrt_le i)
  change Nat.sqrt i - 1 = k
  omega

theorem le_end_last (i : ℕ) : i ≤ roundEnd (last i + 1) := by
  apply Nat.le_of_lt_succ
  rw [Nat.succ_eq_add_one, roundEnd_succ]
  have small : i < (Nat.sqrt i + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.lt_succ_sqrt i
  exact small.trans_le (rounds.monotone (by unfold last; omega))

/-- A one-window comparison on all portfolios supported in a given prefix. -/
def WindowEstimate (W : WorldStream (ℕ → ℚ)) (wait : ℕ → ℕ) (C : ℚ) : Prop :=
  ∀ m k, wait m ≤ k → ∀ q : Portfolio ℕ ℚ, q.support ⊆ range m →
    Spread (W.atDay (roundEnd (k + 1))) eval q 1 → Spread (W.atDay (roundEnd k)) eval q C

/-- Any eligible finite prefix has a computable activation delay.
The factor bounding the shrinkage is uniform in the prefix. -/
def WindowBound (W : WorldStream (ℕ → ℚ)) : Prop :=
  ∃ (wait : ℕ → ℕ) (C : ℚ), Computable wait ∧ 1 ≤ C ∧ WindowEstimate W wait C

/-- Zero spread at the later date must already be zero at the earlier one. -/
theorem WindowEstimate.scale (bound : WindowEstimate W wait C) (one : 1 ≤ C)
    (ready : wait m ≤ k) (sub : q.support ⊆ range m) (nn : 0 ≤ d)
    (width : Spread (W.atDay (roundEnd (k + 1))) eval q d) :
    Spread (W.atDay (roundEnd k)) eval q (C * d) := by
  have posC := zero_lt_one.trans_le one
  have lift (b : ℚ) (pos : 0 < b) (le : d ≤ b) :
      Spread (W.atDay (roundEnd k)) eval q (C * b) := by
    have larger : Spread (W.atDay (roundEnd (k + 1))) eval q b :=
      fun w hw v hv => (width w hw v hv).trans le
    have earlier := bound m k ready _ (Finsupp.support_smul.trans sub) (larger.normalize pos)
    simpa only [smul_inv_smul₀ pos.ne', mul_comm b C] using earlier.smul b pos.le
  rcases nn.eq_or_lt with rfl | pos
  · intro w hw v hv
    rw [mul_zero]
    by_contra! bad
    have bpos := div_pos bad (show 0 < 2 * C by positivity)
    have h := lift _ bpos bpos.le w hw v hv
    field_simp at h
    linarith
  exact lift d pos le_rfl

theorem Boxes.mask_spread (boxes : Boxes W) (A : ℕ → Prop) [DecidablePred A]
    (width : Spread (W.atDay i) eval q d) :
    Spread (W.atDay i) eval (mask_position A q) d := by
  have keep (w) (hw : w ∈ W.atDay i) : (fun j => if A j then w j else 0) ∈ W.atDay i := by
    apply boxes.fill i w hw
    · intro j
      split
      · exact boxes.cube i w hw j
      simp
    simp +contextual
  intro w hw v hv
  rw [value_mask_position, value_mask_position]
  exact width _ (keep w hw) _ (keep v hv)

/-- Pay for both the sampling round and the publication round.
An arbitrary direction can be masked to the enabled coordinates. -/
theorem WindowEstimate.mask (bound : WindowEstimate W wait C) (one : 1 ≤ C)
    (boxes : Boxes W) (delay : ∀ j, wait (j + 1) < block j) (pos : 0 < k) (nn : 0 ≤ d)
    (width : Spread (W.atDay (roundEnd (k + 1))) eval q d) :
    Spread (W.atDay (k ^ 2)) eval (mask_position (fun j => block j ≤ k) q) (C * (C * d)) := by
  let u := mask_position (fun j => block j ≤ k) q
  have c := zero_le_one.trans one
  rcases u.support.eq_empty_or_nonempty with empty | hit
  · have eq : u = 0 := Finsupp.support_eq_empty.mp empty
    intro w hw v hv
    change value w u - value v u ≤ _
    rw [eq, value_zero, value_zero, sub_self]
    positivity
  have sub : u.support ⊆ range (u.support.max' hit + 1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' u.support j hj))
  have active (j) (on : j ∈ u.support) : block j ≤ k := by
    rw [show u.support = _ from Finsupp.support_filter (fun j => block j ≤ k) q] at on
    exact (mem_filter.mp on).2
  have ready := (delay _).trans_le (active _ (max'_mem u.support hit))
  have recent := bound.scale one ready.le sub nn (boxes.mask_spread _ width)
  obtain _ | k := k
  · omega
  have early := bound.scale one (Nat.le_of_lt_succ ready) sub (mul_nonneg c nn) recent
  exact early.mono (W.anti (by have := roundEnd_succ k; omega))

end Rati.LogicalInduction.Universal.Groups
