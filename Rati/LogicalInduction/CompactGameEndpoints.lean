/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameNeighborhood

/-!
# Numerical prices, exact quotes and combined reports

With no extra questions the completion is ordinary rational
coordinatewise closure. Naming every exact quote gives completion
under finite agreement. Two languages can be read together, even
when their questions and answers have different types.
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

def plain (Φ : Type*) : Reports Φ Empty Unit where
  ask i := i.elim
  read i := i.elim

def quotes (Φ : Type*) : Reports Φ Φ ℚ where
  ask j p := p j
  read j := Reads.get j

def combine (R : Reports Φ I X) (B : Reports Φ J Y) : Reports Φ (I ⊕ J) (X ⊕ Y) where
  ask
    | .inl i, p => .inl (R.ask i p)
    | .inr j, p => .inr (B.ask j p)
  read
    | .inl i => (R.read i).map Sum.inl
    | .inr j => (B.read j).map Sum.inr

theorem plain_closure : (plain Φ).closure A = numeric A := by
  ext q
  rw [neighborhood]
  simp [agree, plain]

theorem quotes_closure : (quotes Φ).closure A = hull A := by
  ext q
  rw [neighborhood]
  constructor
  · intro h F
    obtain ⟨r, ⟨fit, eq⟩, _⟩ := h F F 1 one_pos
    exact ⟨r, fit, fun i hi => (eq i hi).symm⟩
  intro h J F ε pos
  classical
  obtain ⟨r, fit, same⟩ := h (J ∪ F)
  exact ⟨r, ⟨fit, fun i hi => (same i (mem_union_left _ hi)).symm⟩, fun i hi => by
    rw [same i (mem_union_right _ hi), sub_self, abs_zero]; exact pos.le⟩

theorem contains_hull (R : Reports Φ I X) : hull A ⊆ R.closure A := by
  classical
  intro q inside
  apply neighborhood.mpr
  intro J F ε pos
  obtain ⟨T, read⟩ := Reads.finite R.read J q
  obtain ⟨r, fit, eq⟩ := inside (T ∪ F)
  exact ⟨r, ⟨fit, fun i hi => (read r (fun _ hj => eq _ (mem_union_left _ hj)) i hi).symm⟩,
    fun i hi => by rw [eq i (mem_union_right _ hi), sub_self, abs_zero]; exact pos.le⟩

theorem numeric_upper (R : Reports Φ I X) : R.closure A ⊆ numeric A := by
  intro q inside F ε pos
  obtain ⟨r, fit, near⟩ := neighborhood.mp inside ∅ F ε pos
  exact ⟨r, fit.1, near⟩

theorem quotes_determine (R : Reports Φ I X) : (quotes Φ).Determines R :=
  determines_iff_subset.mpr fun _ => by rw [quotes_closure]; exact R.contains_hull

theorem determines_plain (R : Reports Φ I X) : R.Determines (plain Φ) :=
  determines_iff_subset.mpr fun _ => by rw [plain_closure]; exact R.numeric_upper

theorem combine_iff : U.Determines (R.combine B) ↔ U.Determines R ∧ U.Determines B := by
  constructor
  · intro h
    constructor
    · intro p i
      obtain ⟨F, ok, force⟩ := h p (.inl i)
      exact ⟨F, ok, fun r pass => Sum.inl.inj (force r pass)⟩
    intro p i
    obtain ⟨F, ok, force⟩ := h p (.inr i)
    exact ⟨F, ok, fun r pass => Sum.inr.inj (force r pass)⟩
  rintro ⟨h, g⟩ p (i | i)
  · obtain ⟨F, ok, force⟩ := h p i
    exact ⟨F, ok, fun r pass => congrArg Sum.inl (force r pass)⟩
  obtain ⟨F, ok, force⟩ := g p i
  exact ⟨F, ok, fun r pass => congrArg Sum.inr (force r pass)⟩

theorem quotes_iff [Countable Φ] :
    (quotes Φ).Joint W eval D ↔ Observers W eval D := by
  have eq : (quotes Φ).rows D = complete D := funext fun _ => quotes_closure
  rw [joint_iff, observers_iff, eq]

theorem plain_iff [Countable Φ] :
    (plain Φ).Joint W eval D ↔ Viable W eval (fun n => numeric (D n)) := by
  have eq : (plain Φ).rows D = fun n => numeric (D n) := funext fun _ => plain_closure
  rw [joint_iff, eq]

theorem plain_known [Countable Φ] :
    (plain Φ).Joint Known.worlds (Known.pay p) D ↔
      Panel.Joint Known.worlds (Known.pay p) D := by
  rw [known_iff, Known.numeric_iff]
  simp only [plain_closure]

end Reports

end Game

end Rati.LogicalInduction.Compact
