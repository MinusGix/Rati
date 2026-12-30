/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchSwitches
import Rati.LogicalInduction.BranchEndpoint

/-!
# A prediction family built around one path

Predict `x` until the first disagreement, then repeat the last observed
bit. Allow at most `d` mistakes. The first `d` bits may be arbitrary, so
the resulting family has splitting rank exactly `d`. A primitive recursive
path gives a primitive recursive predictor on finite lists of bits.
-/

namespace Rati.LogicalInduction.Branching.Odds.Endpoint

variable {x y z : Path} {n m d k : ℕ}

open Effective

/-- A program taking a literal list of past observations. -/
def program (x : Path) (past : List Bool) : Bool :=
  cond (decide (past = history x past.length)) (x past.length) (past.getD (past.length-1) false)

theorem program_primrec (h : Primrec x) : Primrec (program x) := by
  have pre : Primrec (history x) :=
    Primrec.list_map .list_range (g := fun _ i => x i) (h.comp .snd)
  exact Primrec.cond (Primrec.beq.comp .id (pre.comp .list_length)) (h.comp .list_length)
    ((Primrec.list_getD false).comp .id (Primrec.nat_sub.comp .list_length (.const 1)))

def follow (x : Path) : Rule Bool := drive (program x)

theorem follow_online (x : Path) : Online (follow x) := drive_online _

theorem follow_on (same : Same y x n) : follow x y n = x n := by
  simp [follow, drive, program, history_online y x n same]

theorem follow_off (diff : ¬ Same y x n) : follow x y n = echo y n := by
  have ne : history y n ≠ history x n := by
    intro eq
    apply diff
    intro i hi
    have h := get_history y hi
    rw [eq, get_history x hi] at h
    exact (Option.some.inj h).symm
  rw [follow, drive, program, length_history, decide_eq_false ne]
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.getD_eq_getElem?_getD, Nat.add_sub_cancel, get_history y (Nat.lt_succ_self n)]
    rfl

/-- All paths on which the predictor incurs at most `d` errors. -/
def family (x : Path) (d : ℕ) : Set Path := {y | ∀ n, errors (follow x) y n ≤ d}

theorem hit_zero (x : Path) (n : ℕ) : errors (follow x) x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [errors_succ, ih, follow_on (Same.refl _ _), ite_eq_left rfl]

theorem member (x : Path) (d : ℕ) : x ∈ family x d := fun _ => by rw [hit_zero]; omega

theorem rank_upper (x : Path) (d : ℕ) : ¬ Splits (family x d) (d+1) :=
  mistakes_iff.mp ⟨follow x, follow_online x, fun _ h => h⟩

private theorem realize (x y : Path) (le : n ≤ d) :
    ∃ z ∈ family x d, Same z y n := by
  let z := rollout (follow x) y n
  refine ⟨z, fun i => ?_, rollout_agrees _ _ _⟩
  rcases le_total i n with early | late
  · exact (errors_le _ _ i).trans (early.trans le)
  induction late with
  | refl => exact (errors_le _ _ n).trans le
  | @step i hi ih =>
    have eq : follow x z i = z i := (rollout_follows (follow_online x) y hi).symm
    rwa [errors_succ, ite_eq_left eq, Nat.add_zero]

/-- Every possible prefix of length `d` occurs. -/
theorem rank_lower (x : Path) (d : ℕ) : Splits (family x d) d := by
  suffices all : ∀ k n, n+k ≤ d → ∀ (y : Path) (S : Set Path),
      (∀ z ∈ family x d, Same z y n → z ∈ S) → Splits S k from
    all d 0 (by omega) x _ fun _ h _ => h
  intro k
  induction k with
  | zero =>
    intro n le y S sub
    obtain ⟨z, hz, same⟩ := realize x y (n := n) le
    exact .leaf ⟨z, sub z hz same⟩
  | succ k ih =>
    intro n le y S sub
    have branch (b : Bool) : Splits (child S y n b) k := by
      let w : Path := fun i => if i = n then b else y i
      refine ih (n+1) (by omega) w _ (fun z hz same => ?_)
      have old : Same z y n := fun i hi =>
        (same i (hi.trans (Nat.lt_succ_self n))).trans (ite_eq_right hi.ne)
      exact ⟨⟨sub z hz old, old⟩, (same _ (Nat.lt_succ_self n)).trans (ite_eq_left rfl)⟩
    exact .fork y n (branch false) (branch true)

/-- Spend a single mistake now and thereafter predict perfectly by staying
at the new bit. This is possible at every prefix with a spare mistake. -/
theorem deviate (room : errors (follow x) y n + 1 ≤ d) :
    ∃ z ∈ family x d, Same z y n ∧ (∀ i ≥ n, z i = !(follow x y n)) ∧
      ∀ i > n, follow x z i = !(follow x y n) ∧
        errors (follow x) z i = errors (follow x) y n + 1 := by
  let b := !(follow x y n)
  let z : Path := fun i => if i < n then y i else b
  have same : Same z y n := fun i hi => ite_eq_left hi
  have tail (i : ℕ) (hi : n ≤ i) : z i = b := ite_eq_right (not_lt_of_ge hi)
  have diff : follow x y n ≠ z n := by rw [tail n le_rfl]; simp [b]
  have wrong : follow x z n ≠ z n := (follow_online x z y n same).trans_ne diff
  have predict (i : ℕ) (hi : n < i) : follow x z i = b := by
    have off : ¬ Same z x i := fun h =>
      wrong ((follow_on (h.mono hi.le)).trans (h n hi).symm)
    rw [follow_off off]
    cases i with
    | zero => omega
    | succ i => exact tail i (Nat.le_of_lt_succ hi)
  have cost (i : ℕ) (hi : n+1 ≤ i) :
      errors (follow x) z i = errors (follow x) y n + 1 := by
    induction hi with
    | refl =>
      rw [errors_succ, ite_eq_right wrong, errors_online (follow_online x) _ _ _ same]
    | @step i hi ih =>
      rw [errors_succ, predict i hi, tail i (Nat.le_of_succ_le hi), ite_eq_left rfl,
        Nat.add_zero, ih]
  refine ⟨z, fun i => ?_, same, tail, fun i hi => ⟨predict i hi, cost i hi⟩⟩
  rcases le_total i (n+1) with early | late
  · exact (errors_mono _ _ early).trans ((cost _ le_rfl).le.trans room)
  · exact (cost i late).le.trans room

end Rati.LogicalInduction.Branching.Odds.Endpoint
