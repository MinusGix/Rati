/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceFinite
import Rati.LogicalInduction.CompactExistenceRational

/-!
# Countably many funded traders recover the full search problem

With only binary prices, read a row of quotes for each natural
number in a proposed branch. A separate trader keeps testing each
prefix length. Every test that passes once stays satisfied.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

noncomputable def watch (L : Bits → List ℕ → Prop) (u : Bits) (i : ℕ) (P : Path) :=
  Branch.fire (L u) i (tape P)

theorem watch_early (L : Bits → List ℕ → Prop) : Early (watch L) :=
  fun u i _ _ _ eq => Branch.past (L u) i fun j lt => congrArg Profile.bit (eq j lt)

theorem watch_read (read : LocalRule L) : Read (watch L) := by
  classical
  intro i n x
  let xs := List.ofFn fun j : Fin i => (Branch.decode (tape (market x)) j n).getD 0
  obtain ⟨A, prices⟩ := diag_read n x
  obtain ⟨B, check⟩ := inspected read xs x
  refine ⟨A ∪ B, fun y eq => ?_⟩
  have same := prices y fun j hj => eq j (mem_union_left _ hj)
  have law := check y fun j hj => eq j (mem_union_right _ hj)
  dsimp only at law ⊢
  rw [← watch_early L (parameter y) i n _ _ same]
  unfold watch Branch.fire Branch.test
  split
  · dsimp only [xs] at law
    simp only [law]
  rfl

theorem watch_iff :
    Protects bits bitPayoff (bet (watch L) u) P ↔
      ∃ a, Branch.Decodes (tape P) a ∧ ∀ n, L u (node a n) :=
  bet_iff.trans (Branch.iff_decodes (L u) (tape P))

theorem binary_law (L : Bits → List ℕ → Prop) :
    region (bet (watch L)) binary = {u | Through (L u)} := by
  ext u
  constructor
  · rintro ⟨P, _, ok⟩
    obtain ⟨a, _, good⟩ := watch_iff.mp ok
    exact ⟨a, good⟩
  rintro ⟨a, good⟩
  exact ⟨_, binary_quote (Branch.encode a), watch_iff.mpr
    ⟨a, by rw [Profile.tape_quote]; exact Branch.decodes_encode a, good⟩⟩

theorem binary_iff :
    Analytic S ↔ ∃ T : Family ℕ, Local T ∧ Timely T ∧ Funded T ∧ region T binary = S := by
  constructor
  · intro h
    obtain ⟨L, level, law⟩ := h.tree
    exact ⟨_, (watch_read level.read).locality, (watch_early _).causal,
      bet_funded _, (binary_law L).trans (Set.ext law).symm⟩
  rintro ⟨T, read, _, _, rfl⟩
  exact upper read _

def query (u : Bits) (i : ℕ) (P : Path) :=
  Branch.test (fun xs => u (Encodable.encode xs)) i (tape P)

theorem query_eq : query = watch lookup := by
  funext u i P
  exact congrFun (congrFun (Branch.fire_test (fun xs => u (Encodable.encode xs))).symm i) (tape P)

theorem binary_universal :
    Local (bet query) ∧ Timely (bet query) ∧ Funded (bet query) ∧
    region (bet query) binary = trees ∧ ¬ Borel (region (bet query) binary) := by
  rw [query_eq]
  exact ⟨(watch_read lookup_local).locality, (watch_early _).causal, bet_funded _,
    binary_law _, by rw [binary_law]; exact trees_not_borel⟩

theorem no_finite [Finite I] (read : Local T)
    (low : ∀ u i P, Admits binary P → BoundedBelowStream bits bitPayoff P (T u i P)) :
    region T binary ≠ region (bet query) binary := by
  intro same
  exact binary_universal.2.2.2.2 (same ▸ profile_borel (finite_upper read binary_finite low))

end Existence

end Rati.LogicalInduction.Compact
