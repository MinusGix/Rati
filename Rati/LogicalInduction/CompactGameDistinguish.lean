/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameObserved

/-!
# When one concept language determines another

At each price and for each question, a finite set of true facts
must force the answer. The facts, and their number, may depend on
the price and the question. There is no uniform precision hypothesis.
This is exactly the comparison of closures on every possible menu.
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

namespace Reports

variable {R : Reports Φ I X} {S : Finset (Fact Φ I X)} {x : Fact Φ I X}

variable {J Y L Z : Type*} {B : Reports Φ J Y} {U : Reports Φ L Z}

def Determines (R : Reports Φ I X) (B : Reports Φ J Y) :=
  ∀ p j, ∃ F, R.satisfies p F ∧ ∀ r, R.satisfies r F → B.ask j r = B.ask j p

theorem Determines.limits (h : R.Determines B) (lim : R.view.Limit p u) : B.view.Limit p u := by
  refine ⟨fun j => ?_, lim.2⟩
  obtain ⟨F, pass, force⟩ := h p j
  exact (all lim pass).mono force

theorem Determines.subset (h : R.Determines B) (A) : R.closure A ⊆ B.closure A := by
  intro p inside
  obtain ⟨v, lim, fit⟩ := closure_iff.mp inside
  exact closure_iff.mpr ⟨v, h.limits lim, fit⟩

def alternatives (B : Reports Φ J Y) (p : Φ → ℚ) (j : J) :=
  {r | B.ask j r ≠ B.ask j p}

theorem excluded (B : Reports Φ J Y) (p : Φ → ℚ) (j : J) :
    p ∉ B.closure (B.alternatives p j) := by
  intro inside
  let x : Fact Φ J Y := .inr (j, B.ask j p)
  obtain ⟨r, different, same⟩ := inside {x} (by
    intro f hf
    rw [mem_singleton.mp hf]
    exact rfl)
  exact different (same x (mem_singleton_self _))

theorem determines_iff_separated : R.Determines B ↔
    ∀ p j, p ∉ R.closure (B.alternatives p j) := by
  refine ⟨fun h p j hit => B.excluded p j (h.subset _ hit), fun h p j => ?_⟩
  by_contra! bad
  apply h p j
  intro F ok
  obtain ⟨r, pass, ne⟩ := bad F ok
  exact ⟨r, ne, pass⟩

theorem determines_iff_subset : R.Determines B ↔ ∀ A, R.closure A ⊆ B.closure A :=
  ⟨Determines.subset, fun h => determines_iff_separated.mpr fun p j hit =>
    B.excluded p j (h _ hit)⟩

theorem Determines.refl (R : Reports Φ I X) : R.Determines R :=
  determines_iff_subset.mpr (fun _ => Set.Subset.rfl)

theorem Determines.trans (left : R.Determines B) (right : B.Determines U) : R.Determines U :=
  determines_iff_subset.mpr fun A => (left.subset A).trans (right.subset A)

theorem Determines.control (h : R.Determines B) {z : Strategy Φ}
    (ok : Controlled B.view z) : Controlled R.view z :=
  fun n H p v lim => ok n H p v (h.limits lim)

theorem Determines.joint (h : R.Determines B) (ok : R.Joint W eval D) : B.Joint W eval D :=
  fun f act control => ok f act fun k => h.control (control k)

theorem Determines.selects (h : R.Determines B) (ok : R.Selects C V W eval D) :
    B.Selects C V W eval D :=
  fun e act control => ok e act fun t k => h.control (control t k)

end Reports

end Game

end Rati.LogicalInduction.Compact
