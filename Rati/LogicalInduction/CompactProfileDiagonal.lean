/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileClosure
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.List

/-!
# A strict separation by coding closed tests

Index a bit by two test indices and one finite observed word. A single
tape can store all the viable prefixes of countably many closed tests.
Run these tests on the tape itself. Diagonalization gives a countable
intersection of Fσ sets whose complement has no such representation.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}

def word (u : Bits) (n : ℕ) := List.ofFn (fun j : Fin n => u j.val)

def address (i j : ℕ) (u : Bits) (n : ℕ) :=
  Encodable.encode (i, j, word u n)

theorem address_eq {a b : ℕ} (eq : address i j u n = address a b v m) :
    i = a ∧ j = b ∧ n = m ∧ Same n u v := by
  obtain ⟨rfl, rest⟩ := Prod.mk.inj (Encodable.encode_injective eq)
  obtain ⟨rfl, words⟩ := Prod.mk.inj rest
  have sizes : n = m := by simpa [word] using congrArg List.length words
  subst m
  have same := List.ofFn_injective words
  exact ⟨rfl, rfl, rfl, fun k lt => congrFun same ⟨k, lt⟩⟩

theorem same_address (same : Same n u v) : address i j u n = address i j v n := by
  have eq : word u n = word v n :=
    congrArg List.ofFn (funext fun k : Fin n => same k.val k.isLt)
  rw [address, address, eq]

def Row (i j : ℕ) : Set Bits := {u | ∀ n, u (address i j u n) = true}

theorem row_closed (i j : ℕ) : Closed (Row i j) := by
  intro u miss
  obtain ⟨n, bad⟩ := not_forall.mp miss
  refine ⟨max n (address i j u n + 1), fun v same good => bad ?_⟩
  rw [same _ ((Nat.lt_succ_self _).trans_le (le_max_right ..)),
    same_address (i := i) (j := j) (same.mono (le_max_left ..))]
  exact good n

def diagonal : Set Bits := {u | ∀ i, ∃ j, u ∈ Row i j}

theorem diagonal_class : PiThree diagonal :=
  ⟨fun i => {u | ∃ j, u ∈ Row i j}, fun i => ⟨Row i, row_closed i, fun _ => Iff.rfl⟩,
    fun _ => Iff.rfl⟩

/-- Every matrix of closed sets agrees with the encoded tests at its code. -/
theorem represent (B : ℕ → ℕ → Set Bits) (closed : ∀ i j, Closed (B i j)) :
    ∃ e : Bits, ∀ i j, e ∈ B i j ↔ e ∈ Row i j := by
  classical
  let viable (a : ℕ) := ∃ i j v n, v ∈ B i j ∧ address i j v n = a
  let e (a) := decide (viable a)
  refine ⟨e, fun i j => ⟨fun yes n => ?_, fun good => ?_⟩⟩
  · exact decide_eq_true ⟨i, j, e, n, yes, rfl⟩
  by_contra no
  obtain ⟨n, out⟩ := closed i j e no
  obtain ⟨a, b, v, m, ok, equal⟩ := of_decide_eq_true (good n)
  obtain ⟨rfl, rfl, _, same⟩ := address_eq equal.symm
  exact out v same ok

theorem diagonal_strict : ¬ PiThree diagonalᶜ := by
  rintro ⟨A, forms, rule⟩
  unfold FSigma at forms
  choose B closed law using forms
  obtain ⟨e, agree⟩ := represent B closed
  have same : e ∈ diagonalᶜ ↔ e ∈ diagonal :=
    (rule e).trans (forall_congr' fun i => (law i e).trans (exists_congr fun j => agree i j))
  exact iff_not_self same.symm

end Rati.LogicalInduction.Compact.Profile
