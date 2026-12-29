/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Simultaneous finite tests

Each coordinate has its own finite menu. A rejected assignment needs
only a finite witness, which can depend on the assignment. Testing
all finite sets of constraints and all finite sets of coordinates
then suffices. Neither index set needs to be countable.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Filter

variable {C V A J : Type*}

/-- A fixed coordinate has an eventual value along an ultrafilter
whenever it is eventually confined to a finite set. -/
theorem settle {u : Ultrafilter J} {f : J → V} {s : Finset V}
    (h : ∀ᶠ j in u, f j ∈ s) : ∃ v ∈ s, ∀ᶠ j in u, f j = v := by
  have mem : (s : Set V) ∈ u.map f := Ultrafilter.mem_map.mpr h
  obtain ⟨v, hv, eq⟩ := Ultrafilter.eq_pure_of_finite_mem s.finite_toSet mem
  have hit : ({v} : Set V) ∈ u.map f := by rw [eq]; exact Ultrafilter.mem_pure.mpr rfl
  exact ⟨v, hv, Ultrafilter.mem_map.mp hit⟩

/-- Every finite part of the resulting assignment is realized on a
trial that already passes any specified finite list of tests. -/
theorem select (menu : C → Finset V) (pass : A → (C → V) → Prop)
    (trials : ∀ (S : Finset A) (F : Finset C), ∃ x : C → V,
      (∀ a ∈ S, pass a x) ∧ ∀ c ∈ F, x c ∈ menu c) :
    ∃ x : C → V, (∀ c, x c ∈ menu c) ∧ ∀ (S : Finset A) (F : Finset C),
      ∃ y : C → V, (∀ a ∈ S, pass a y) ∧ ∀ c ∈ F, x c = y c := by
  classical
  choose z good allowed using trials
  let u := Ultrafilter.of (atTop : Filter (Finset A × Finset C))
  have large (S : Finset A) (F : Finset C) :
      ∀ᶠ i in u, (S,F) ≤ i := (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  have safe (c : C) : ∀ᶠ (i : Finset A × Finset C) in u, z i.1 i.2 c ∈ menu c :=
    (large ∅ {c}).mono fun i le => allowed _ _ _ (le.2 (mem_singleton_self _))
  choose x ok fixed using fun c => settle (safe c)
  refine ⟨x, ok, fun S F => ?_⟩
  have all : ∀ᶠ (i : Finset A × Finset C) in u, ∀ c ∈ F, z i.1 i.2 c = x c :=
    (eventually_all_finset F).mpr fun c _ => fixed c
  obtain ⟨i, le, agree⟩ := ((large S ∅).and all).exists
  exact ⟨z i.1 i.2, fun _ h => good _ _ _ (le.1 h), fun c h => (agree c h).symm⟩

/-- Local witnesses are required only at assignments allowed by the
menus and only in case of failure. -/
theorem simultaneous (menu : C → Finset V) (pass : A → (C → V) → Prop)
    (closed : ∀ a x, (∀ c, x c ∈ menu c) → ¬ pass a x →
      ∃ F : Finset C, ∀ y, (∀ c ∈ F, x c = y c) → ¬ pass a y)
    (trials : ∀ (S : Finset A) (F : Finset C), ∃ x : C → V,
      (∀ a ∈ S, pass a x) ∧ ∀ c ∈ F, x c ∈ menu c) :
    ∃ x : C → V, (∀ c, x c ∈ menu c) ∧ ∀ a, pass a x := by
  obtain ⟨x, ok, hits⟩ := select menu pass trials
  refine ⟨x, ok, fun a => ?_⟩
  by_contra fail
  obtain ⟨F, reason⟩ := closed a x ok fail
  obtain ⟨y, good, agree⟩ := hits {a} F
  exact reason y agree (good _ (mem_singleton_self a))

end Rati.LogicalInduction.Compact
