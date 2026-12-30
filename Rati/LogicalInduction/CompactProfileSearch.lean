/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfile

/-!
# Turning countable search into a stream of trading dates

Try one closed alternative at a time. Advance exactly when the
observed prefix rules out the current alternative. Some alternative
is true precisely when the advances eventually stop.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}

def Past (f : Bits → Bits) := ∀ ⦃u v : Bits⦄ ⦃n⦄, Same n u v → f u n = f v n

def Quiet (u : Bits) := ∃ N, ∀ n ≥ N, u n = false

theorem quiet_iff : Quiet u ↔ ¬ ∀ N, ∃ n ≥ N, u n = true := by
  push Not
  simp only [Quiet, Bool.not_eq_true]

def Possible (S : Set Bits) (u : Bits) (n : ℕ) : Prop := ∃ v ∈ S, Same n u v

theorem Same.possible (h : Same n u v) : Possible S u n ↔ Possible S v n :=
  ⟨fun ⟨w, ok, e⟩ => ⟨w, ok, h.symm.trans e⟩, fun ⟨w, ok, e⟩ => ⟨w, ok, h.trans e⟩⟩

open Classical in
noncomputable def guess (A : ℕ → Set Bits) (u : Bits) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := guess A u n
    if Possible (A k) u n then k else k + 1

open Classical in
noncomputable def fire (A : ℕ → Set Bits) (u : Bits) (n : ℕ) :=
  if Possible (A (guess A u n)) u n then false else true

theorem same_guess (h : Same n u v) : guess A u n = guess A v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have same := h.mono (Nat.le_succ n)
    rw [guess, guess]
    by_cases ok : Possible (A (guess A u n)) u n
    · have other := same.possible.mp ok
      rw [ih same] at other
      rw [ite_eq_left ok, ite_eq_left other, ih same]
    have other := same.possible.not.mp ok
    rw [ih same] at other
    rw [ite_eq_right ok, ite_eq_right other, ih same]

theorem past (A : ℕ → Set Bits) : Past (fire A) := by
  intro u v n h
  unfold fire
  by_cases ok : Possible (A (guess A u n)) u n
  · have other := h.possible.mp ok
    rw [same_guess h] at other
    rw [ite_eq_left ok, ite_eq_left other]
  have other := h.possible.not.mp ok
  rw [same_guess h] at other
  rw [ite_eq_right ok, ite_eq_right other]

theorem step (A : ℕ → Set Bits) (u : Bits) (n : ℕ) :
    guess A u (n+1) = guess A u n ↔ fire A u n = false := by
  unfold fire
  rw [guess]
  split <;> simp

theorem monotone (A : ℕ → Set Bits) (u : Bits) : Monotone (guess A u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [guess]
  split <;> omega

theorem stops (hit : u ∈ A i) : Quiet (fire A u) := by
  classical
  have bound (n) : guess A u n ≤ i := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [guess]
      split
      · exact ih
      next no =>
        exact lt_of_le_of_ne ih fun eq => no ⟨u, eq.symm ▸ hit, Same.refl _ _⟩
  let s := (range (i+1)).filter (fun j => ∃ n, guess A u n = j)
  have mem (n) : guess A u n ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound n)), n, rfl⟩
  have ex : s.Nonempty := ⟨_, mem 0⟩
  obtain ⟨N, eq⟩ := (mem_filter.mp (s.max'_mem ex)).2
  refine ⟨N, fun n le => (step A u n).mp ?_⟩
  exact le_antisymm ((s.le_max' _ (mem (n+1))).trans
    (eq.symm.trans_le (monotone A u le))) (monotone A u (Nat.le_succ _))

theorem sound (closed : ∀ i, Closed (A i)) (stop : Quiet (fire A u)) :
    ∃ i, u ∈ A i := by
  obtain ⟨N, quiet⟩ := stop
  have fixed (n) (le : N ≤ n) : guess A u n = guess A u N := by
    induction n, le using Nat.le_induction with
    | base => rfl
    | succ n le ih => exact ((step A u n).mpr (quiet n le)).trans ih
  refine ⟨guess A u N, ?_⟩
  by_contra out
  obtain ⟨j, rule⟩ := closed _ u out
  have le := le_max_left N j
  have ready : Possible (A (guess A u N)) u (max N j) := by
    have yes := quiet _ le
    simpa [fire, fixed _ le] using yes
  obtain ⟨v, yes, same⟩ := ready
  exact rule v (same.mono (le_max_right ..)) yes

theorem FSigma.schedule (h : FSigma S) : ∃ f, Past f ∧ ∀ u, u ∈ S ↔ Quiet (f u) := by
  obtain ⟨A, closed, eq⟩ := h
  exact ⟨fire A, past _, fun u => (eq u).trans
    ⟨fun ⟨_, hit⟩ => stops hit, sound closed⟩⟩

end Rati.LogicalInduction.Compact.Profile
