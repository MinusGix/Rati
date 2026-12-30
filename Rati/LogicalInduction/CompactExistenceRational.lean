/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceOrder
import Rati.LogicalInduction.CompactExistenceDiagonal

/-!
# A single funded trader realizes every analytic existence condition

The reduced denominator of quote j encodes the jth natural number
of a proposed branch. At date pair(i,k) check its prefix of length
i. A rejected node therefore causes arbitrarily late activations.
The universal case reads just one external bit for each check.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

def digits (P : Path) (j : ℕ) := (P j j).den - 1

def propose (a : ℕ → ℕ) : Path := fun j _ => ((a j + 1 : ℕ) : ℚ)⁻¹

theorem proposal (a : ℕ → ℕ) : Admits rational (propose a) := by
  intro n j
  have one : (1 : ℚ) ≤ ((a n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos (a n)
  exact ⟨by unfold propose; positivity, inv_le_one_of_one_le₀ one⟩

theorem digits_propose (a : ℕ → ℕ) : digits (propose a) = a := by
  funext j
  simp only [digits, propose, Rat.inv_natCast_den_of_pos (Nat.succ_pos _)]
  rfl

open Classical in
noncomputable def challenge (L : Bits → List ℕ → Prop) (u : Bits) (_ : Unit)
    (P : Path) (n : ℕ) : Bool :=
  decide (¬ L u (node (digits P) n.unpair.1))

theorem prior (eq : ∀ j < n, P j j = Q j j) :
    node (digits P) n.unpair.1 = node (digits Q) n.unpair.1 := by
  apply node_eq.mpr
  have le : n.unpair.1 ≤ n := (Nat.left_le_pair ..).trans_eq (Nat.pair_unpair n)
  exact fun j lt => congrArg (fun q : ℚ => q.den - 1) (eq j (lt.trans_le le))

theorem challenge_early (L : Bits → List ℕ → Prop) : Early (challenge L) := by
  intro u _ n P Q eq
  classical
  rw [Bool.eq_iff_iff, challenge, challenge, decide_eq_true_eq, decide_eq_true_eq, prior eq]

theorem challenge_read (read : LocalRule L) : Read (challenge L) := by
  classical
  intro a n x
  obtain ⟨A, prices⟩ := diag_read n x
  obtain ⟨B, check⟩ := inspected read (node (digits (market x)) n.unpair.1) x
  refine ⟨A ∪ B, fun y eq => ?_⟩
  have same := prices y fun j hj => eq j (mem_union_left _ hj)
  have law := check y fun j hj => eq j (mem_union_right _ hj)
  dsimp only at law ⊢
  rw [Bool.eq_iff_iff, challenge, challenge, decide_eq_true_eq, decide_eq_true_eq,
    ← prior same, law]

theorem challenge_correct :
    Protects bits bitPayoff (bet (challenge L) u) P ↔ ∀ n, L u (node (digits P) n) := by
  rw [bet_iff]
  constructor
  · intro ok i
    obtain ⟨N, off⟩ := ok ()
    simpa [challenge] using off (Nat.pair i N) (Nat.right_le_pair ..)
  exact fun ok _ => ⟨0, fun n _ => by simp [challenge, ok _]⟩

theorem rational_law (L : Bits → List ℕ → Prop) :
    region (bet (challenge L)) rational = {u | Through (L u)} := by
  ext u
  constructor
  · rintro ⟨P, _, ok⟩
    exact ⟨digits P, challenge_correct.mp ok⟩
  rintro ⟨a, good⟩
  exact ⟨_, proposal a, challenge_correct.mpr (by rw [digits_propose]; exact good)⟩

theorem rational_iff :
    Analytic S ↔ ∃ T : Family Unit, Local T ∧ Timely T ∧ Funded T ∧ region T rational = S := by
  constructor
  · intro h
    obtain ⟨L, level, law⟩ := h.tree
    exact ⟨_, (challenge_read level.read).locality, (challenge_early _).causal,
      bet_funded _, (rational_law L).trans (Set.ext law).symm⟩
  rintro ⟨T, read, _, _, rfl⟩
  exact upper_one read _

def lookup (u : Bits) (xs : List ℕ) := u (Encodable.encode xs) = true

theorem lookup_local : LocalRule lookup :=
  fun xs => (Reads.get (Encodable.encode xs)).map (· = true)

def request (u : Bits) (_ : Unit) (P : Path) (n : ℕ) : Bool :=
  !u (Encodable.encode (node (digits P) n.unpair.1))

theorem request_eq : request = challenge lookup := by
  funext u a P n
  simp [request, challenge, lookup]

theorem universal :
    Local (bet request) ∧ Timely (bet request) ∧ Funded (bet request) ∧
    region (bet request) rational = trees ∧ ¬ Borel (region (bet request) rational) := by
  rw [request_eq]
  exact ⟨(challenge_read lookup_local).locality, (challenge_early _).causal, bet_funded _,
    rational_law _, by rw [rational_law]; exact trees_not_borel⟩

end Existence

end Rati.LogicalInduction.Compact
