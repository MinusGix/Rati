/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactComputableTree

/-!
# Using the first price to specify a witness

For each instance a, the first diagonal price encodes a candidate d.
One funded trader tests all stages s of a predicate on (a,d,s). This
realizes arbitrary primitive recursive tests with one existential and
one universal natural number quantifier. Whenever a solution exists,
a constant price works.
-/

namespace Rati.LogicalInduction.Compact.ComputableSearch

open OpenFrontier Universal.Effective
open Profile (Path Strategy)
open Rati.LogicalInduction.Compact.Existence (digits propose node)
open scoped Universal.Groups.Program

variable {α : Type*} {test : α → ℕ × ℕ → Bool}

/-- Check stage s at length s+1. The empty word is always accepted. -/
def first (test : α → ℕ × ℕ → Bool) (a : α) (xs : List ℕ) : Bool :=
  if xs.length = 0 then true else test a (xs.getD 0 0, xs.length - 1)

def judge (test : α → ℕ × ℕ → Bool) := trade (first test)

open Primrec in
theorem first_prim [Primcodable α] (ok : Primrec₂ test) : Primrec₂ (first test) :=
  Primrec.ite (Primrec.eq.comp (list_length.comp snd) (const 0)) (const true)
    (ok.comp fst (((list_getD 0).comp snd (const 0)).pair
      (nat_sub.comp (list_length.comp snd) (const 1))))

theorem judge_primitive [Primcodable α] (ok : Primrec₂ test) : Primitive (judge test) :=
  primitive (first_prim ok)

theorem judge_safe (test : α → ℕ × ℕ → Bool) (a : α) (P : Path) :
    ¬ ExploitsStream bits bitPayoff P (judge test a P) ↔
      ∀ s, test a (digits P 0, s) = true := by
  rw [judge, safe_iff]
  have step (s : ℕ) : first test a (node (digits P) (s + 1)) = test a (digits P 0, s) := by
    simp [first, node, List.getD_eq_getElem?_getD]
  constructor
  · exact fun good s => (step s).symm.trans (good _)
  rintro good (_|s)
  · simp [first, node]
  exact (step s).trans (good _)

/-- It is enough to use the single price 1/(d+1) at every date and claim. -/
theorem judge_solvable (test : α → ℕ × ℕ → Bool) (a : α) :
    Solvable (judge test a) ↔ ∃ d : ℕ, ∀ s, test a (d, s) = true := by
  constructor
  · rintro ⟨P, _, safe⟩
    exact ⟨digits P 0, (judge_safe _ _ _).mp safe⟩
  rintro ⟨d, good⟩
  refine ⟨_, Existence.proposal (fun _ => d), (judge_safe _ _ _).mpr ?_⟩
  rw [Existence.digits_propose]
  exact good

theorem judge_constant (test : α → ℕ × ℕ → Bool) (a : α) :
    Solvable (judge test a) ↔ ∃ p : ℚ, Solves (judge test a) (fun _ _ => p) := by
  constructor
  · rintro ⟨P, valid, safe⟩
    refine ⟨P 0 0, fun _ _ => valid 0 0,
      (judge_safe test a (fun _ _ => P 0 0)).mpr ?_⟩
    exact (judge_safe test a P).mp safe
  exact fun ⟨_, yes⟩ => ⟨_, yes⟩

/-- Choosing a safe first quote is computationally equivalent to
choosing a witness. A uniform choice of entire paths is unnecessary. -/
theorem selector_iff [Primcodable α] (test : α → ℕ × ℕ → Bool) :
    (∃ p : α → ℚ, Computable p ∧
      ∀ a, ∃ P : Path, P 0 0 = p a ∧ Solves (judge test a) P) ↔
    ∃ d : α → ℕ, Computable d ∧ ∀ a s, test a (d a, s) = true := by
  constructor
  · rintro ⟨p, comp, good⟩
    refine ⟨fun a => (p a).den - 1, digit_prim.to_comp.comp comp, fun a => ?_⟩
    obtain ⟨P, price, _, safe⟩ := good a
    dsimp only
    rw [← price]
    exact (judge_safe test a P).mp safe
  rintro ⟨d, comp, good⟩
  refine ⟨_, price_prim.to_comp.comp comp, fun a =>
    ⟨propose (fun _ => d a), rfl, Existence.proposal _, (judge_safe _ _ _).mpr ?_⟩⟩
  rw [Existence.digits_propose]
  exact good a

end Rati.LogicalInduction.Compact.ComputableSearch
