/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileDiagonal
import Rati.LogicalInduction.CompactProfileSearch

/-!
# A single test universal for the third Borel level

Read a tape as a countable array of bits. Require each row to
contain finitely many ones. Every countable intersection of Fσ
sets reduces to this test, by a map that reads only earlier bits
of its input.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}

theorem Closed.pull {g : Bits → Bits} (h : Closed S) (read : ∀ i, Reads (fun u => g u i)) :
    Closed {u | g u ∈ S} := by
  intro u out
  obtain ⟨n, bad⟩ := h _ out
  obtain ⟨F, ok⟩ := Reads.finite (u := fun i u => g u i) read (range n) u
  refine ⟨F.sup id + 1, fun v same => bad _ fun j lt => ?_⟩
  exact ok v (fun k hk => same k (Nat.lt_succ_of_le (le_sup (f := id) hk))) j (mem_range.mpr lt)

theorem FSigma.pull {g : Bits → Bits} (h : FSigma S) (read : ∀ i, Reads (fun u => g u i)) :
    FSigma {u | g u ∈ S} := by
  obtain ⟨A, ok, spec⟩ := h
  exact ⟨fun i => {u | g u ∈ A i}, fun i => (ok i).pull read, fun u => spec (g u)⟩

theorem PiThree.pull {g : Bits → Bits} (h : PiThree S) (read : ∀ i, Reads (fun u => g u i)) :
    PiThree {u | g u ∈ S} := by
  obtain ⟨A, ok, spec⟩ := h
  exact ⟨fun i => {u | g u ∈ A i}, fun i => (ok i).pull read, fun u => spec (g u)⟩

theorem Past.read {g : Bits → Bits} (p : Past g) (i : ℕ) : Reads (fun u => g u i) :=
  fun _ => ⟨range i, fun _ same => p (fun _ lt => same _ (mem_range.mpr lt))⟩

def Rows : Set Bits := {u | ∀ i, Quiet (fun j => u (Nat.pair i j))}

theorem PiThree.reduction (h : PiThree S) : ∃ g, Past g ∧ ∀ u, u ∈ S ↔ g u ∈ Rows := by
  obtain ⟨A, good, law⟩ := h
  choose f past ok using fun i => (good i).schedule
  let g (u : Bits) (n : ℕ) := f n.unpair.1 u n.unpair.2
  refine ⟨g, ?_, fun u => ?_⟩
  · intro u v n same
    have le : n.unpair.2 ≤ n := (Nat.right_le_pair ..).trans_eq (Nat.pair_unpair n)
    exact past n.unpair.1 (same.mono le)
  rw [law]
  apply forall_congr'
  intro i
  simpa [g] using ok i u

theorem rows_strict : ¬ PiThree Rowsᶜ := by
  obtain ⟨g, past, ok⟩ := diagonal_class.reduction
  intro assumed
  have same : diagonalᶜ = {u | g u ∈ Rowsᶜ} := Set.ext fun u => (ok u).not
  apply diagonal_strict
  rw [same]
  exact assumed.pull past.read

end Rati.LogicalInduction.Compact.Profile
