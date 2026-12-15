/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.PulseMemory

/-!
# What an early state means

At an optimal early tick every state can be named by a count of positives
on a history with no gaps. Gaps permit several interpretations of the same
observations. A reported bit forces a particular update of the label.
-/

@[expose] public section

namespace Rati.Physics.Stream

variable {M : Type} {r : Reader M} {e f t : ℕ}

/-- At early ticks the possible positive counts obtained by filling gaps
must overlap whenever the reader merges two histories. -/
theorem overlap (ok : r.Exact e f (horizon e f)) {x y : Log}
    (time : x.length = y.length) (early : x.length ≤ f + 1)
    (gx : x.count none ≤ e) (gy : y.count none ≤ e) (eq : r.state x = r.state y) :
    x.count (some true) ≤ y.count (some true) + y.count none := by
  have cx := counts x
  have cy := counts y
  have bad : ¬ Opposed e f (horizon e f - y.length) y x :=
    fun h => h.distinct ok time.symm (by unfold horizon; omega) eq.symm
  rw [opposed_iff] at bad
  unfold horizon at bad
  omega

/-- A canonical input naming a state at tick t. -/
def standard (t : ℕ) (i : Fin (t + 1)) : Log :=
  List.replicate i.val (some true) ++ List.replicate (t - i.val) (some false)

private theorem standard_spec (i : Fin (t + 1)) : (standard t i).length = t ∧
    (standard t i).count (some true) = i.val ∧ (standard t i).count none = 0 := by
  simp [standard, List.count_replicate, Nat.add_sub_of_le (show i.val ≤ t by omega)]

/-- At minimum width each history has a unique label, and the label lies
between the number of observed positives and that number plus the gaps. -/
theorem early_label [Fintype M] (ok : r.Exact e f (horizon e f))
    (early : t ≤ f + 1) (tight : r.width t ≤ t + 1)
    {x : Log} (len : x.length = t) (gx : x.count none ≤ e) :
    ∃! i : Fin (t + 1), r.state x = r.state (standard t i) ∧
      x.count (some true) ≤ i.val ∧ i.val ≤ x.count (some true) + x.count none := by
  classical
  let label (i : Fin (t + 1)) : {s // r.Reached t s} :=
    ⟨r.state (standard t i), standard t i, (standard_spec i).1, rfl⟩
  have le (i j : Fin (t + 1)) (eq : label i = label j) : i ≤ j := by
    obtain ⟨li, oi, gi⟩ := standard_spec i
    obtain ⟨lj, oj, gj⟩ := standard_spec j
    have he : r.state (standard t i) = r.state (standard t j) := congrArg Subtype.val eq
    have h := overlap ok (li.trans lj.symm) (li.le.trans early) (by omega) (by omega) he
    omega
  have inj : Function.Injective label :=
    fun i j h => le_antisymm (le i j h) (le j i h.symm)
  have onto := ((Fintype.bijective_iff_injective_and_card label).mpr
    ⟨inj, le_antisymm (Fintype.card_le_of_injective _ inj)
      (tight.trans (Fintype.card_fin _).symm.le)⟩).2
  obtain ⟨i, eq⟩ := onto ⟨r.state x, x, len, rfl⟩
  have he : r.state x = r.state (standard t i) := congrArg Subtype.val eq.symm
  obtain ⟨li, oi, gi⟩ := standard_spec i
  have lo := overlap ok (len.trans li.symm) (len.le.trans early) gx (by omega) he
  have hi := overlap ok (li.trans len.symm) (li.le.trans early) (by omega) gx he.symm
  exact ⟨i, ⟨he, by omega, by omega⟩, fun j hj => inj (Subtype.ext (hj.1.symm.trans he))⟩

/-- The transition between labels is forced on actual reports. With an
allowed erasure it can stay or advance one position. -/
theorem label_step (ok : r.Exact e f (horizon e f)) (early : t ≤ f)
    (i : Fin (t + 1)) (j : Fin (t + 2)) (a : Report) (allowed : a = none → 1 ≤ e)
    (eq : r.step t (r.state (standard t i)) a = r.state (standard (t + 1) j)) :
    match a with
    | some true => j.val = i.val + 1
    | some false => j.val = i.val
    | none => j.val = i.val ∨ j.val = i.val + 1 := by
  obtain ⟨li, oi, gi⟩ := standard_spec i
  obtain ⟨lj, oj, gj⟩ := standard_spec j
  have same : r.state (standard t i ++ [a]) = r.state (standard (t + 1) j) := by
    rw [Reader.state_step, li, eq]
  have gaps : (standard t i ++ [a]).count none ≤ e := by
    cases a <;> simp [gi, allowed]
  have time : (standard t i ++ [a]).length = (standard (t + 1) j).length := by simp [li, lj]
  have lo := overlap ok time (by omega) gaps (by omega) same
  have hi := overlap ok time.symm (by omega) (by omega) gaps same.symm
  rcases a with _ | (_ | _) <;> simp [oi, oj, gi, gj] at lo hi ⊢ <;> omega

/-- Exchange the roles of positive and negative reports, preserving erasures. -/
def Reader.dual (q : Reader M) : Reader M where
  start := q.start
  step t s a := q.step t s (a.map Bool.not)
  finish s := !(q.finish s)

theorem Reader.dual_exact {n : ℕ} (ok : r.Exact e f n) : r.dual.Exact e f n := by
  let flip := Option.map Bool.not
  have run (t : ℕ) (s : M) (xs : Log) :
      r.dual.advance t s xs = r.advance t s (xs.map flip) := by
    induction xs generalizing t s with
    | nil => rfl
    | cons a xs ih => exact ih _ _
  have swapped (b : Bool) (xs : Log) :
      (xs.map flip).count none = xs.count none ∧
      (xs.map flip).count (some b) = xs.count (some (!b)) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases b <;> rcases a with _ | (_ | _) <;> simp [flip] at ih ⊢ <;> omega
  intro b xs len valid
  have good : Valid e f (!b) (xs.map flip) := by
    simpa [Valid, (swapped b xs).1, (swapped b xs).2] using valid
  have out := ok (!b) _ (by simpa using len) good
  rw [Reader.state, run]
  change (!r.finish (r.state (xs.map flip))) = b
  rw [out, Bool.not_not]

end Rati.Physics.Stream
