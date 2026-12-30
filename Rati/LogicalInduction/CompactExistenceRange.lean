/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceGrids

/-!
# Choosing the grid after seeing the program

Each date has a finite set of entire price vectors across all
bit inputs. Thus a single countable family, even varying over
a compact set of descriptions, can be protected using one finite
grid per cell chosen in advance of the input.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

theorem finite_image {α : Type*} {f : Bits → α} (h : Reads f) : (Set.range f).Finite := by
  classical
  obtain ⟨F, same⟩ := h.uniform fun _ => univ
  let extend (v : F → Bool) (j : ℕ) := if hj : j ∈ F then v ⟨j, hj⟩ else false
  apply (Set.finite_range (fun v => f (extend v))).subset
  rintro _ ⟨u, rfl⟩
  refine ⟨fun j => u j.val, (same u (fun _ => mem_univ _) _ ?_).symm⟩
  intro c hc
  simp [extend, hc]

namespace Language

theorem finite_rows [Countable I] {C : Programs I} (h : Described C) :
    ∃ P : Bits → Path, (∀ n, Reads fun u => P u n) ∧
      (∀ n, (Set.range fun u => P u n).Finite) ∧
      ∀ u, Admits rational (P u) ∧ Protects bits bitPayoff (traders C u) (P u) := by
  obtain ⟨P, read, good⟩ := h.rational_path
  exact ⟨P, read, fun n => finite_image (read n), good⟩

theorem choose_grid [Countable I] {C : Programs I} (h : Described C) :
    ∃ D, FiniteMenus D ∧ (∀ n j, D n j ⊆ rational n j) ∧
      region (traders C) D = Set.univ ∧ Solver (traders C) D := by
  obtain ⟨P, read, good⟩ := h.rational_path
  let D : Prices := fun n j => Set.range fun u => P u n j
  have finite (n j) : (D n j).Finite := finite_image ((read n).map fun p => p j)
  have fit (u) : Admits D (P u) := fun _ _ => ⟨u, rfl⟩
  refine ⟨D, finite, ?_, Set.eq_univ_of_forall fun u => ⟨P u, fit u, (good u).2⟩,
    P, fun n j => observed ((read n).map (fun p => p j)), fun u _ => ⟨fit u, (good u).2⟩⟩
  rintro n j _ ⟨u, rfl⟩
  exact (good u).1 n j

end Language

end Existence

end Rati.LogicalInduction.Compact
