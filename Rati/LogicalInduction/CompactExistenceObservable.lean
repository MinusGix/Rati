/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceBorel

/-!
# Borel tests of countable observations

A rule returning a rational quote is observable if the preimage of
every single quote is Borel. This allows infinite looks at the input,
complements and countable alternatives. No effective presentation is
required.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)
variable {α β ι : Type*} {f : Bits → α} {S : Set Bits}

def Observable (f : Bits → α) := ∀ a, Borel {u | f u = a}

theorem Borel.const (p : Prop) : Borel {_u : Bits | p} :=
  .basic fun _ miss => ⟨0, fun _ _ => miss⟩

theorem Observable.const (x : α) : Observable fun _ => x := fun _ => Borel.const _

theorem observed (read : Reads f) : Observable f :=
  fun a => .basic (closed_of_reads read (· = a))

theorem Observable.test [Countable α] (h : Observable f) {A : α → Set Bits}
    (good : ∀ a, Borel (A a)) : Borel {u | u ∈ A (f u)} := by
  have eq : {u | u ∈ A (f u)} = {u | ∃ a, u ∈ {v | f v = a} ∩ A a} := by
    ext
    simp
  rw [eq]
  exact Borel.any fun a => (h a).and (good a)

theorem Observable.bind [Countable α] (h : Observable f) {g : α → Bits → β}
    (good : ∀ a, Observable (g a)) : Observable fun u => g (f u) u :=
  fun b => h.test (A := fun a => {u | g a u = b}) fun a => good a b

theorem Observable.map [Countable α] (h : Observable f) (g : α → β) :
    Observable fun u => g (f u) :=
  h.bind (g := fun a _ => g a) fun _ => Observable.const _

theorem Observable.pair [Countable α] [Countable β] {g : Bits → β}
    (a : Observable f) (b : Observable g) : Observable fun u => (f u, g u) :=
  a.bind (g := fun x u => (x, g u)) fun x => b.map (Prod.mk x)

theorem Observable.tuple [Countable ι] {g : Bits → ι → α}
    (h : ∀ i, Observable fun u => g u i) : Observable g := by
  intro a
  have eq : {u | g u = a} = {u | ∀ i, g u i = a i} := Set.ext fun _ => funext_iff
  rw [eq]
  exact Borel.each (U := fun i => {u | g u i = a i}) fun i => h i (a i)

theorem Closed.pull [Countable α] {V : Set (ℕ → α)} {g : Bits → ℕ → α}
    (h : Closed V) (obs : ∀ i, Observable fun u => g u i) :
    Borel {u | g u ∈ V} := by
  let prefixAt (n : ℕ) (x : ℕ → α) := fun i : Fin n => x i.val
  let viable (n : ℕ) (p : Fin n → α) := ∃ x ∈ V, prefixAt n x = p
  have eq : {u | g u ∈ V} = {u | ∀ n, viable n (prefixAt n (g u))} := by
    ext u
    refine ⟨fun yes _ => ⟨_, yes, rfl⟩, fun all => ?_⟩
    by_contra no
    obtain ⟨n, reject⟩ := h _ no
    obtain ⟨x, good, same⟩ := all n
    exact reject x (fun j lt => congrFun same.symm ⟨j, lt⟩) good
  rw [eq]
  apply Borel.all (U := fun n => {u | viable n (prefixAt n (g u))})
  intro n
  have view : Observable fun u => prefixAt n (g u) :=
    Observable.tuple (fun i => obs i.val)
  exact view.test (A := fun p => {_u | viable n p}) fun _ => Borel.const _

theorem Borel.pull [Countable α] {V : Set (ℕ → α)} {g : Bits → ℕ → α}
    (h : Borel V) (obs : ∀ i, Observable fun u => g u i) :
    Borel {u | g u ∈ V} := by
  induction h with
  | basic closed => exact closed.pull obs
  | compl _ ih => exact ih.compl
  | union _ ih => exact Borel.union ih

end Existence

end Rati.LogicalInduction.Compact
