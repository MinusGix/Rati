/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.DriftBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One writable bit and a drifting binary convention

The writer sees a fair bit i, independent of the three reports. The reader
sees i flipped with probability d. It knows its current setting, the saved
bit and the last report. Both stages may also use private fresh randomness.
-/

@[expose] public section

namespace Rati.Physics.Stream.Triple.Drift

/-- Save a one with probability save i a b. Override the last report c
with probability flip j c s when the read setting is j and memory is s. -/
structure Code where
  save : Bool → Bool → Bool → ℚ
  flip : Bool → Bool → Bool → ℚ
  save_ok : ∀ i a b, 0 ≤ save i a b ∧ save i a b ≤ 1
  flip_ok : ∀ j c s, 0 ≤ flip j c s ∧ flip j c s ≤ 1

namespace Code

variable (P : Code) (d : ℚ)

/-- Conditional probability of overriding c from bit s, given write setting i. -/
def read (i c s : Bool) := blend d (P.flip i c s) (P.flip (!i) c s)

def change (i c a b : Bool) :=
  blend (P.save i a b) (P.read d i c false) (P.read d i c true)

def total (c a b : Bool) := P.change d false c a b + P.change d true c a b

def risk (x : Word) : ℚ :=
  let p := P.total d x.2.2 x.1 x.2.1 / 2
  if truth x = x.2.2 then p else 1 - p

theorem total_eq (i c a b : Bool) :
    P.total d c a b = P.change d i c a b + P.change d (!i) c a b := by
  cases i <;> simp [total, add_comm]

theorem risk_clean (b : Bool) : P.risk d (clean b) = P.total d b b b / 2 := by
  simp [risk, truth, clean]

theorem risk_late (b : Bool) : P.risk d (late b) = 1 - P.total d (!b) b b / 2 := by
  cases b <;> simp [risk, truth, late]

theorem risk_split (a c : Bool) :
    P.risk d (splitPair a c) = P.total d c a (!a) / 2 := by
  cases a <;> simp [risk, truth, splitPair]

private theorem range (i c a b s : Bool) :
    min (P.read d i c s) (P.read d i c (!s)) ≤ P.change d i c a b ∧
    P.change d i c a b ≤ max (P.read d i c s) (P.read d i c (!s)) := by
  let x := P.read d i c false
  let y := P.read d i c true
  have p := P.save_ok i a b
  suffices min x y ≤ P.change d i c a b ∧ P.change d i c a b ≤ max x y by
    cases s
    · exact this
    · rw [min_comm, max_comm]
      exact this
  change min x y ≤ (1 - P.save i a b) * x + P.save i a b * y ∧
    (1 - P.save i a b) * x + P.save i a b * y ≤ max x y
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr p.2),
      mul_le_mul_of_nonneg_left (min_le_right x y) p.1]
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.mpr p.2),
      mul_le_mul_of_nonneg_left (le_max_right x y) p.1]

variable {P d} {z : ℚ}

/-- A putative improvement would have to reject c often on !c,!c,c
and hardly ever on c,c,c. Work with twice the averaged probabilities. -/
private theorem separate (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (ok : ∀ x, P.risk d x ≤ z) (cheap : z * (4 - 2 * d) < 1) (c : Bool) :
    2 - 2 * z ≤ P.total d c (!c) (!c) ∧
    1 - d < P.total d c (!c) (!c) - P.total d c c c := by
  have a := ok (late (!c))
  have b := ok (clean c)
  rw [risk_late, Bool.not_not] at a
  rw [risk_clean] at b
  have big : 1 - d < 2 - 4 * z := by
    by_contra! no
    linarith only [mul_le_mul_of_nonneg_right no (show 0 ≤ 2 - d by linarith), cheap,
      mul_nonneg l (show 0 ≤ 1 - d by linarith)]
  constructor <;> linarith

private theorem peak_at (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (ok : ∀ x, P.risk d x ≤ z) (cheap : z * (4 - 2 * d) < 1)
    (i c s : Bool) (pref : P.read d i c (!s) ≤ P.read d i c s) :
    1 - (1 - d) * (2 * z) ≤ P.read d i c s := by
  obtain ⟨high, sep⟩ := separate l h ok cheap c
  rw [P.total_eq d i] at high
  rw [P.total_eq d i, P.total_eq d i] at sep
  have a := (P.range d i c (!c) (!c) s).2
  have b := (P.range d i c c c s).1
  rw [max_eq_left pref] at a
  rw [min_eq_right pref] at b
  have u := (P.range d (!i) c (!c) (!c) s).2
  have v := (P.range d (!i) c c c s).1
  have top := P.flip_ok (!i) c s
  apply peak (u := P.flip i c (!s)) l h top.1 top.2 (P.flip_ok (!i) c (!s)).2
  all_goals
    unfold read at a b u v
    simp only [Bool.not_not] at u v
    linarith only [a, b, u, v, high, sep]

private theorem diff {x y : ℚ} (a : 0 ≤ x ∧ x ≤ 1) (b : 0 ≤ y ∧ y ≤ 1) :
    UnitDiff (x - y) := by
  unfold UnitDiff
  constructor <;> linarith

/-- Each register value must favor overriding one of the two last reports. -/
private theorem opposite_columns (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (ok : ∀ x, P.risk d x ≤ z) (cheap : z * (4 - 2 * d) < 1) (i : Bool) :
    0 < (P.read d i false true - P.read d i false false) *
        (P.read d i true false - P.read d i true true) := by
  have f := (separate l h ok cheap false).2
  have g := (separate l h ok cheap true).2
  rw [P.total_eq d i, P.total_eq d i] at f g
  have eq (c s t : Bool) : P.read d i c s - P.read d i c t =
      blend d (P.flip i c s - P.flip i c t) (P.flip (!i) c s - P.flip (!i) c t) := by
    unfold read blend
    ring
  rw [eq, eq]
  apply aligned (a := P.save i true true - P.save i false false) l h
    (diff (P.save_ok (!i) true true) (P.save_ok (!i) false false))
    (diff (P.flip_ok i false true) (P.flip_ok i false false))
    (diff (P.flip_ok (!i) false true) (P.flip_ok (!i) false false))
    (diff (P.flip_ok i true false) (P.flip_ok i true true))
    (diff (P.flip_ok (!i) true false) (P.flip_ok (!i) true true))
  all_goals
    simp only [change, read, Bool.not_false, Bool.not_true, Bool.not_not, blend] at f g ⊢
    linarith only [f, g]

private theorem split_cost (l : 0 ≤ d) (h : d ≤ 1 / 2)
    (ok : ∀ x, P.risk d x ≤ z) (cheap : z * (4 - 2 * d) < 1) (i : Bool) :
    1 - (1 - d) * (2 * z) ≤ P.change d i false false true + P.change d i true false true := by
  have bound (s : Bool) : 1 - (1 - d) * (2 * z) ≤ P.read d i false s + P.read d i true s := by
    have nn (c : Bool) : 0 ≤ P.read d i c s :=
      add_nonneg (mul_nonneg (by linarith) (P.flip_ok i c s).1)
        (mul_nonneg l (P.flip_ok (!i) c s).1)
    have m := opposite_columns l h ok cheap i
    have either : P.read d i false (!s) ≤ P.read d i false s ∨
        P.read d i true (!s) ≤ P.read d i true s := by
      rcases mul_pos_iff.mp m with ⟨x, y⟩ | ⟨x, y⟩ <;>
        cases s <;> simp only [Bool.not_false, Bool.not_true] <;>
          first | left; linarith | right; linarith
    rcases either with p | p
    · exact (peak_at l h ok cheap i false s p).trans (le_add_of_nonneg_right (nn true))
    · exact (peak_at l h ok cheap i true s p).trans (le_add_of_nonneg_left (nn false))
  have p := P.save_ok i false true
  unfold change blend
  linarith only [mul_le_mul_of_nonneg_left (bound false) (sub_nonneg.mpr p.2),
    mul_le_mul_of_nonneg_left (bound true) p.1]

/-- Sharp lower bound over all randomized writers and readers. -/
theorem lower (l : 0 ≤ d) (h : d ≤ 1 / 2) (ok : ∀ x, P.risk d x ≤ z) :
    1 ≤ z * (4 - 2 * d) := by
  by_contra! cheap
  have f := ok (splitPair false false)
  have g := ok (splitPair false true)
  simp only [risk_split, total, Bool.not_false] at f g
  linarith only [f, g, cheap, split_cost l h ok cheap false, split_cost l h ok cheap true]

end Code

end Rati.Physics.Stream.Triple.Drift
