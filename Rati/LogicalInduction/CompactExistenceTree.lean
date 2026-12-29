/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceBorel
import Rati.LogicalInduction.CompactBranch

/-!
# Trees of finite witnesses

A parameter is a bit stream. At level n a tree is allowed to read
its first n bits to test a node. Existence of a branch through such
trees describes exactly the analytic sets. More generally a test
may make arbitrary finite reads of the parameter at each node.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)

variable {u v : Bits} {a b : ℕ → ℕ} {n m i j : ℕ}
  {S : Set Bits} {L : Bits → List ℕ → Prop}

def node (a : ℕ → ℕ) (n : ℕ) := List.ofFn (fun j : Fin n => a j.val)

theorem length (a : ℕ → ℕ) (n : ℕ) : (node a n).length = n := by simp [node]

theorem node_eq : node a n = node b n ↔ Agree n a b := by
  constructor
  · intro eq
    have same := List.ofFn_injective eq
    exact fun j lt => congrFun same ⟨j, lt⟩
  exact fun same => congrArg List.ofFn (funext fun j : Fin n => same j j.isLt)

def Through (ok : List ℕ → Prop) := ∃ a, ∀ n, ok (node a n)

def Level (L : Bits → List ℕ → Prop) :=
  ∀ xs u v, Agree xs.length u v → (L u xs ↔ L v xs)

def LocalRule (L : Bits → List ℕ → Prop) := ∀ xs, Reads fun u => L u xs

theorem Level.read (ok : Level L) : LocalRule L :=
  fun xs u => ⟨range xs.length, fun v eq => propext (ok xs u v
    (fun j lt => eq j (mem_range.mpr lt)))⟩

theorem LocalRule.analytic (read : LocalRule L) : Analytic {u | Through (L u)} := by
  refine ⟨fun u a => ∀ n, L u (node a n), fun u a miss => ?_, fun _ => Iff.rfl⟩
  obtain ⟨n, out⟩ := not_forall.mp miss
  obtain ⟨k, same⟩ := agree_of_finite (read (node a n)) u
  refine ⟨max k n, fun v b eq init hit => out ?_⟩
  rw [same v (eq.mono (le_max_left ..)), node_eq.mpr (init.mono (le_max_right ..))]
  exact hit _

/-- A node is viable if some closed witness extends the pair of prefixes. -/
theorem Analytic.tree (h : Analytic S) :
    ∃ L, Level L ∧ ∀ u, u ∈ S ↔ Through (L u) := by
  obtain ⟨R, closed, law⟩ := h
  let L (u : Bits) (xs : List ℕ) := ∃ v b, R v b ∧ Agree xs.length u v ∧ node b xs.length = xs
  have move (xs : List ℕ) (u v : Bits) (same : Agree xs.length u v) :
      L u xs → L v xs := by
    rintro ⟨w, b, good, eq, endNode⟩
    exact ⟨w, b, good, same.symm.trans eq, endNode⟩
  refine ⟨L, fun xs u v same => ⟨move xs u v same, move xs v u same.symm⟩, fun u => ?_⟩
  rw [law]
  constructor
  · rintro ⟨a, ok⟩
    exact ⟨a, fun n => ⟨u, a, ok, Agree.refl _ _, by rw [length]⟩⟩
  rintro ⟨a, ok⟩
  refine ⟨a, ?_⟩
  by_contra bad
  obtain ⟨n, reject⟩ := closed u a bad
  obtain ⟨v, b, good, eq, hit⟩ := ok n
  rw [length] at eq hit
  exact reject v b eq (node_eq.mp hit.symm) good

theorem tree_iff : Analytic S ↔ ∃ L, Level L ∧ ∀ u, u ∈ S ↔ Through (L u) := by
  refine ⟨Analytic.tree, ?_⟩
  rintro ⟨L, le, law⟩
  rw [show S = {u | Through (L u)} from Set.ext law]
  exact le.read.analytic

def trees : Set Bits := {u | Through (fun xs => u (Encodable.encode xs) = true)}

theorem trees_analytic : Analytic trees :=
  LocalRule.analytic (L := fun u xs => u (Encodable.encode xs) = true)
    fun xs => (Reads.get (Encodable.encode xs)).map (· = true)

theorem Analytic.reduction (h : Analytic S) :
    ∃ f : Bits → Bits, (∀ i, Reads fun u => f u i) ∧ ∀ u, u ∈ S ↔ f u ∈ trees := by
  classical
  obtain ⟨L, level, law⟩ := h.tree
  let f (u : Bits) (i : ℕ) := decide (L u ((Encodable.decode i : Option (List ℕ)).getD []))
  refine ⟨f, fun i => (level.read _).map (fun p => decide p), fun u => ?_⟩
  rw [law]
  simp [trees, Through, f]

end Existence

end Rati.LogicalInduction.Compact
