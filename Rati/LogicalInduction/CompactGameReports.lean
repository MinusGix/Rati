/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameView

/-!
# A language of exact reports alongside numerical prices

A report is any named question about the current row whose answer
is determined by finitely many entries at each input. Traders may
use its answer exactly. In every finite test preserve strict price
comparisons and the requested answers.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

open Filter

variable {I X : Type*} {A : Set (Φ → ℚ)} {u : Ultrafilter (Φ → ℚ)}

structure Reports (Φ I X : Type*) where
  ask : I → (Φ → ℚ) → X
  read : ∀ i, Reads (ask i)

/-- A strict comparison or an exact answer. -/
abbrev Fact (Φ I X : Type*) := (Gamble Φ ℚ × Gamble Φ ℚ) ⊕ (I × X)

namespace Reports

variable {R : Reports Φ I X} {S : Finset (Fact Φ I X)} {x : Fact Φ I X}

def view (R : Reports Φ I X) : View Φ where
  finite := True
  extra p v := ∀ i, ∀ᶠ r in v, R.ask i r = R.ask i p

def holds (R : Reports Φ I X) (p : Φ → ℚ) : Fact Φ I X → Prop
  | .inl (a, b) => value a p < value b p
  | .inr (i, y) => R.ask i p = y

def satisfies (R : Reports Φ I X) (p : Φ → ℚ) (S : Finset (Fact Φ I X)) :=
  ∀ x ∈ S, R.holds p x

def closure (R : Reports Φ I X) (A : Set (Φ → ℚ)) : Set (Φ → ℚ) :=
  {p | ∀ S, R.satisfies p S → ∃ q ∈ A, R.satisfies q S}

def rows (R : Reports Φ I X) (D : ℕ → Set (Φ → ℚ)) (i : ℕ) := R.closure (D i)

theorem include_rows (R : Reports Φ I X) : A ⊆ R.closure A :=
  fun p fit _ pass => ⟨p, fit, pass⟩

theorem closed (R : Reports Φ I X) (A : Set (Φ → ℚ)) :
    R.closure (R.closure A) = R.closure A := by
  refine Set.Subset.antisymm (fun p h S hp => ?_) (include_rows R)
  obtain ⟨q, hq, hit⟩ := h S hp
  exact hq S hit

theorem entails (lim : R.view.Limit p u) (ok : R.holds p x) :
    ∀ᶠ r in u, R.holds r x := by
  rcases x with ⟨a, b⟩ | ⟨i, y⟩
  · exact lim.2 a b ok
  exact (lim.1 i).mono fun _ eq => eq.trans ok

theorem all (lim : R.view.Limit p u) (h : R.satisfies p S) :
    ∀ᶠ r in u, R.satisfies r S :=
  (eventually_all_finset S).mpr fun x hx => entails lim (h x hx)

theorem closure_iff : p ∈ R.closure A ↔
    ∃ v, R.view.Limit p v ∧ ∀ᶠ r in v, r ∈ A := by
  classical
  constructor
  · intro inside
    let T (S : Finset (Fact Φ I X)) := S.filter (R.holds p)
    choose z fit pass using fun S => inside (T S) (fun _ mem => (mem_filter.mp mem).2)
    let v := Ultrafilter.of (atTop : Filter (Finset (Fact Φ I X)))
    have single (x) (hx : R.holds p x) : ∀ᶠ r in v.map z, R.holds r x := by
      have late : ∀ᶠ F : Finset (Fact Φ I X) in v, {x} ≤ F :=
        (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
      exact Ultrafilter.mem_map.mpr (late.mono fun F ge =>
        pass F x (mem_filter.mpr ⟨ge (mem_singleton_self _), hx⟩))
    exact ⟨v.map z, ⟨fun i => single (.inr (i, R.ask i p)) rfl,
      fun a b lt => single (.inl (a, b)) lt⟩, Ultrafilter.mem_map.mpr
        (Eventually.of_forall fit)⟩
  rintro ⟨_, lim, fit⟩ S ok
  exact (fit.and (all lim ok)).exists

theorem mark_reads (a : Gamble Φ ℚ) : Reads fun p => value a p := by
  intro p
  exact ⟨a.2.support, fun _ eq => congrArg (a.1 + ·) (Universal.value_congr eq)⟩

theorem holds_reads (R : Reports Φ I X) (x) : Reads fun p => R.holds p x := by
  rcases x with ⟨a, b⟩ | ⟨i, y⟩
  · exact ((mark_reads a).pair (mark_reads b)).map fun z => z.1 < z.2
  exact (R.read i).map fun z => z = y

theorem satisfies_reads (R : Reports Φ I X) (S) : Reads fun p => R.satisfies p S := by
  intro p
  obtain ⟨F, same⟩ := Reads.finite (u := fun x q => R.holds q x) R.holds_reads S p
  refine ⟨F, fun q eq => ?_⟩
  exact propext (forall_congr' fun x => forall_congr' fun hx =>
    Iff.of_eq (same q eq x hx))

end Reports

end Game

end Rati.LogicalInduction.Compact
