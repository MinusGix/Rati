/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceBorel
import Rati.LogicalInduction.CompactProfileUpper

/-!
# Safety at specified prices is Borel

The input alphabet can be infinite. A trader's mark and the flag
saying whether a given world is live only have to be determined by
finitely many input coordinates at each history. There is no bound
on the number of worlds.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

variable {α β : Type*} {x y : ℕ → α} {a b : ℕ → ℕ}
  {m n i j : ℕ} {S T : Set (ℕ → α)} {U : ℕ → Set (ℕ → α)}

variable {R World I : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [Archimedean R] {D : Table ℕ α I World R}

def limited (D : Table ℕ α I World R) (i : I) (f : R → R) : Set (ℕ → α) :=
  {x | ∃ B, ∀ n w, w ∈ (D i n x).live → f ((D i n x).mark w) ≤ B}

theorem bound_borel (read : Pointwise D) (i : I) (f : R → R) :
    Borel (limited D i f) := by
  let atMost (k : ℕ) (z : ℕ × World) := {x | z.2 ∈ (D i z.1 x).live →
    f ((D i z.1 x).mark z.2) ≤ k}
  have closed (k z) : Closed (atMost k z) :=
    closed_of_reads (read i z) fun d => d.1 → f d.2 ≤ k
  have eq : limited D i f = {x | ∃ k, ∀ z, x ∈ atMost k z} := by
    ext x
    constructor
    · rintro ⟨B, ok⟩
      obtain ⟨k, le⟩ := exists_nat_ge B
      exact ⟨k, fun z hw => (ok _ _ hw).trans le⟩
    rintro ⟨k, good⟩
    exact ⟨k, fun n w => good (n, w)⟩
  rw [eq]
  exact Borel.union (U := fun k => {x | ∀ z, x ∈ atMost k z}) fun k =>
    .basic (Closed.all (closed k))

theorem safe_borel [Countable I] (read : Pointwise D) :
    Borel {x | Safe D x} := by
  let A (i) := limited D i id ∪ (limited D i Neg.neg)ᶜ
  have form (i) : Borel (A i) := (bound_borel read i id).or (bound_borel read i Neg.neg).compl
  have eq : {x | Safe D x} = {x | ∀ i, x ∈ A i} := by
    ext x
    apply forall_congr'
    intro i
    have high : x ∈ limited D i id ↔
        ¬ ∀ B, ∃ n w, w ∈ (D i n x).live ∧ B < (D i n x).mark w := by
      push Not
      rfl
    have low : x ∈ limited D i Neg.neg ↔
        ∃ B, ∀ n w, w ∈ (D i n x).live → -B ≤ (D i n x).mark w := by
      simp only [limited, Set.mem_ofPred_eq, neg_le]
    dsimp only [A]
    rw [Set.mem_union, Set.mem_compl_iff, high, low]
    exact not_and_or.trans or_comm
  rw [eq]
  exact Borel.each form

end Existence

end Rati.LogicalInduction.Compact
