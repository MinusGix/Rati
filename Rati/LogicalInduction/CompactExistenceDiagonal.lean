/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceTree

/-!
# An analytic set of trees with nonanalytic complement

The bits of a single sequence encode a table of decisions on pairs of
prefixes. Evaluate this table on the sequence itself. If the opposite
decision had a closed witness, encoding its prefix tree would force a
contradiction at the code.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)

variable {u v : Bits} {a b : ℕ → ℕ} {n m i j : ℕ}
  {S : Set Bits} {L : Bits → List ℕ → Prop}

def address (u : Bits) (l : List ℕ) :=
  Encodable.encode (Profile.word u l.length, l)

theorem address_eq {l k : List ℕ} (h : address u l = address v k) :
    l = k ∧ Agree l.length u v := by
  obtain ⟨words, rfl⟩ := Prod.mk.inj (Encodable.encode_injective h)
  have same := List.ofFn_injective words
  exact ⟨rfl, fun j lt => congrFun same ⟨j, lt⟩⟩

def self (u : Bits) (l : List ℕ) := u (address u l) = true

theorem self_local : LocalRule self := by
  intro l u
  refine ⟨insert (address u l) (range l.length), fun v eq => ?_⟩
  have agree : Profile.word u l.length = Profile.word v l.length :=
    congrArg List.ofFn (funext fun j : Fin l.length =>
      eq j (mem_insert_of_mem (mem_range.mpr j.isLt)))
  have same : address u l = address v l := by rw [address, address, agree]
  dsimp only [self]
  rw [eq _ (mem_insert_self ..), same]

def diagonal : Set Bits := {u | Through (self u)}

theorem diagonal_strict : ¬ Analytic diagonalᶜ := by
  classical
  intro h
  obtain ⟨L, good, law⟩ := h.tree
  let e (i : ℕ) := decide (∃ u l, address u l = i ∧ L u l)
  have same (l) : L e l ↔ self e l := by
    constructor
    · exact fun yes => decide_eq_true ⟨e, l, rfl, yes⟩
    intro yes
    obtain ⟨u, xs, eq, hit⟩ := of_decide_eq_true yes
    obtain ⟨rfl, matchBits⟩ := address_eq eq
    exact (good _ u e matchBits).mp hit
  have loop : e ∈ diagonalᶜ ↔ e ∈ diagonal :=
    (law e).trans (exists_congr fun a => forall_congr' fun n => same (node a n))
  exact iff_not_self loop.symm

theorem trees_strict : ¬ Analytic treesᶜ := by
  intro h
  obtain ⟨f, read, law⟩ := self_local.analytic.reduction
  have eq : diagonalᶜ = {u | f u ∈ treesᶜ} := Set.ext fun u => (law u).not
  exact diagonal_strict (eq.symm ▸ h.pull read)

theorem trees_not_borel : ¬ Borel trees := fun h => trees_strict h.both.2

end Existence

end Rati.LogicalInduction.Compact
