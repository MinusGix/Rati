/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistencePaths
import Rati.LogicalInduction.CompactExistenceSelection

/-!
# Can a single Borel rule produce the market?

A solver gives a total path for every input. It may return anything
on an unsolvable input. Even with that permission, the existence
region must be Borel since we can check the proposed answer. When
there are only countably many paths, enumeration always suffices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}
variable {f : Bits → Path}

def Visible (f : Bits → Path) := ∀ n j, Observable fun u => f u n j

def Solver (T : Family I) (D : Prices) :=
  ∃ f : Bits → Path, Visible f ∧ ∀ u ∈ region T D,
    Admits D (f u) ∧ Protects bits bitPayoff (T u) (f u)

def record (f : Bits → Path) (u : Bits) (i : ℕ) :=
  (u i, Encodable.encode (f u i.unpair.1 i.unpair.2))

theorem Visible.read (h : Visible f) (i : ℕ) :
    Observable fun u => record f u i :=
  (observed (Reads.get i)).pair ((h _ _).map Encodable.encode)

theorem quotes_record (f : Bits → Path) (u : Bits) : quotes (record f u) = f u := by
  funext i j
  simp [quotes, priceAt, record]

theorem Visible.check [Countable I] (h : Visible f) (locality : Local T) (D : Prices) :
    Borel {u | Admits D (f u) ∧ Protects bits bitPayoff (T u) (f u)} := by
  have test := ((Borel.basic (menus D)).and (fixed_prices locality)).pull (g := record f) h.read
  change Borel {u | Admits D (quotes (record f u)) ∧
    Protects bits bitPayoff (T u) (quotes (record f u))} at test
  simp only [quotes_record] at test
  exact test

theorem Solver.borel [Countable I] (answer : Solver T D) (locality : Local T) :
    Borel (region T D) := by
  obtain ⟨f, h, ok⟩ := answer
  have eq : region T D = {u | Admits D (f u) ∧ Protects bits bitPayoff (T u) (f u)} :=
    Set.ext fun u => ⟨ok u, fun yes => ⟨f u, yes⟩⟩
  rw [eq]
  exact h.check locality D

theorem solver_paths [Countable I] [Countable (Paths D)] (h : Local T) :
    Solver T D := by
  cases isEmpty_or_nonempty (Paths D) with
  | inl empty =>
    refine ⟨fun _ _ _ => 0, fun _ _ => Observable.const _, fun _ yes => ?_⟩
    obtain ⟨P, legal, _⟩ := yes
    exact isEmptyElim (⟨P, legal⟩ : Paths D)
  | inr live =>
    have ok (q : Paths D) : Borel (atPath T q.val) := by
      have v : Visible (fun _ => q.val) := fun _ _ => Observable.const _
      have eq : atPath T q.val =
          {u | Admits D q.val ∧ Protects bits bitPayoff (T u) q.val} :=
        Set.ext fun _ => ⟨fun yes => ⟨q.property, yes⟩, And.right⟩
      rw [eq]
      exact v.check h D
    obtain ⟨f, obs, hit⟩ := Borel.pick ok
    refine ⟨fun u => (f u).val, fun n j => obs.map (fun q => q.val n j), fun u existsPath =>
      ⟨(f u).property, hit u ?_⟩⟩
    rw [path_union] at existsPath
    exact existsPath

theorem solver_few [Countable I] (h : Local T) (few : (Many D).Finite) : Solver T D := by
  let := countable_paths few
  exact solver_paths h

end Existence

end Rati.LogicalInduction.Compact
