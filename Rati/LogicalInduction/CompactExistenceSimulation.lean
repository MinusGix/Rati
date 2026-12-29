/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceComparison

/-!
# A Borel check of a proposed simulation

A relation uses one bit per pair of nodes. For any fixed pair of
nodes and legal move, a valid response can be found by countable
search. The only function quantified over is the proposed relation.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)
namespace Comparison

variable {L M : Bits → Test} {u v : Bits} {s t : Node}

abbrev Joint := ℕ → Bool × ℕ

def source (x : Joint) : Bits := fun i => (x i).1

def proposed (x : Joint) (s t : Node) := (x (Encodable.encode (s,t))).2 = 1

def asks (s t : Node) : Set Joint := {x | proposed x s t}

def permits (L : Bits → Test) (s : Node) (i : ℕ) : Set Joint :=
  {x | Legal (L (source x)) s i}

def obeys (L M : Bits → Test) (s t : Node) (i : ℕ) : Set Joint :=
  {x | proposed x s t → Legal (L (source x)) s i →
    ∃ j, Legal (M (source x)) t j ∧ proposed x (s.concat i) (t.concat j)}

def check (L M : Bits → Test) : Set Joint :=
  asks [] [] ∩ {x | ∀ s t i, x ∈ obeys L M s t i}

theorem represents (u : Bits) (R : Relation) :
    ∃ a, proposed (pack u a) = R := by
  classical
  let table (i) := ∃ s t, Encodable.encode (s,t) = i ∧ R s t
  refine ⟨fun i => if table i then 1 else 0, ?_⟩
  funext s t
  have iff : table (Encodable.encode (s,t)) ↔ R s t := by
    constructor
    · rintro ⟨p, q, eq, hit⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Encodable.encode_injective eq)
      exact hit
    exact fun hit => ⟨s, t, rfl, hit⟩
  simp only [proposed, pack, iff]
  split <;> simp_all

theorem asks_borel (s t) : Borel (asks s t) :=
  .basic (closed_of_reads (Reads.get (Encodable.encode (s,t))) (fun d : Bool × ℕ => d.2 = 1))

theorem permits_borel (h : LocalRule L) (s i) : Borel (permits L s i) := by
  have visible (z) : Borel {x | L (source x) z} :=
    .basic (closed_of_reads ((h z).comp (u := source) fun j => (Reads.get j).map Prod.fst) id)
  exact (visible []).and (visible _)

theorem obeys_borel (left : LocalRule L) (right : LocalRule M) (s t i) :
    Borel (obeys L M s t i) := by
  let V j := permits M t j ∩ asks (s.concat i) (t.concat j)
  have answer : Borel {x | ∃ j, x ∈ V j} := Borel.union fun j =>
    (permits_borel right t j).and (asks_borel ..)
  have eq : obeys L M s t i =
      (asks s t)ᶜ ∪ ((permits L s i)ᶜ ∪ {x | ∃ j, x ∈ V j}) := by
    ext x
    simp only [obeys, V, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
      asks, permits, imp_iff_not_or]
  rw [eq]
  exact (asks_borel s t).compl.or ((permits_borel left s i).compl.or answer)

theorem check_borel (left : LocalRule L) (right : LocalRule M) :
    Borel (check L M) := by
  apply (asks_borel [] []).and
  exact Borel.each (U := fun s => {x | ∀ t i, x ∈ obeys L M s t i}) fun s =>
    Borel.each (U := fun t => {x | ∀ i, x ∈ obeys L M s t i}) fun t =>
      Borel.all (obeys_borel left right s t)

def matchable (L M : Bits → Test) := {u | Can (L u) (M u) [] []}

theorem analytic (left : LocalRule L) (right : LocalRule M) : Analytic (matchable L M) := by
  have eq : matchable L M = projected (check L M) := by
    ext u
    constructor
    · rintro ⟨R, start, rule⟩
      obtain ⟨a, rfl⟩ := represents u R
      exact ⟨a, start, rule⟩
    rintro ⟨a, start, rule⟩
    exact ⟨proposed (pack u a), start, rule⟩
  rw [eq]
  exact (check_borel left right).both.1.project

end Comparison

end Existence

end Rati.LogicalInduction.Compact
