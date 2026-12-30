/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameDistinguish
import Rati.LogicalInduction.CompactGameKnown

/-!
# A single bit can witness any failure of determination

If two languages of reports differ in what they can determine,
one fixed truth assignment and one stationary menu suffice to
exhibit the difference. On countable claim languages this only
needs a single yes or no question, even when the original space
of reports or answers is uncountable.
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

open Known

open scoped Classical in
noncomputable def bit (B : Reports Φ J Y) (p : Φ → ℚ) (j : J) : Reports Φ Unit Bool where
  ask _ q := decide (B.ask j q = B.ask j p)
  read _ := (B.read j).map fun y => decide (y = B.ask j p)

theorem observes_bit (B : Reports Φ J Y) (p : Φ → ℚ) (j : J) :
    B.Determines (B.bit p j) := by
  intro q _
  let x : Fact Φ J Y := .inr (j, B.ask j q)
  refine ⟨{x}, fun f hf => ?_, fun r same => ?_⟩
  · rw [mem_singleton.mp hf]
    exact rfl
  have eq : B.ask j r = B.ask j q := same x (mem_singleton_self _)
  classical
  exact congrArg (fun y => decide (y = B.ask j p)) eq

theorem bit_excludes (B : Reports Φ J Y) (p : Φ → ℚ) (j : J) :
    p ∉ (B.bit p j).closure (B.alternatives p j) := by
  have eq : (B.bit p j).alternatives p () = B.alternatives p j := by
    ext q
    simp [alternatives, bit]
  rw [← eq]
  exact excluded _ _ _

theorem stationary_iff :
    Viable worlds (pay p) (R.rows (fun _ => A)) ↔ p ∈ R.closure A := by
  rw [viable_iff]
  constructor
  · intro ok
    obtain ⟨n, fit⟩ := ok.2.exists
    exact fit
  intro fit
  exact ⟨fun _ => ⟨p, fit⟩, Eventually.of_forall fun _ => fit⟩

variable [Countable Φ]

theorem one_bit (bad : ¬ R.Determines B) :
    ∃ p j, R.Joint worlds (pay p) (fun _ => B.alternatives p j) ∧
      ∃ z, Legal (B.bit p j).view z ∧ Funded worlds (pay p) z ∧
        Defeats worlds (pay p) (fun _ => B.alternatives p j) z := by
  rw [determines_iff_separated] at bad
  push Not at bad
  obtain ⟨p, j, fit⟩ := bad
  exact ⟨p, j, joint (stationary_iff.mpr fit),
    attack (fun ok => B.bit_excludes p j (stationary_iff.mp ok))⟩

theorem determines_iff_stationary : R.Determines B ↔
    ∀ p A, R.Joint worlds (pay p) (fun _ => A) → B.Joint worlds (pay p) (fun _ => A) := by
  refine ⟨fun h _ _ => h.joint, fun h => ?_⟩
  by_contra bad
  obtain ⟨p, j, ok, z, legal, funded, high⟩ := one_bit bad
  exact ((B.observes_bit p j).joint (h p _ ok)).answers.reject legal funded high

theorem determines_iff_protection : R.Determines B ↔
    ∀ (Ω : Type) (W : WorldStream Ω) (eval : Ω → Φ → ℚ) D,
      R.Joint W eval D → B.Joint W eval D :=
  ⟨fun h _ _ _ _ => h.joint,
    fun h => determines_iff_stationary.mpr fun p _ => h Unit worlds (pay p) _⟩

theorem known_iff :
    R.Joint worlds (pay p) D ↔
      (∀ n, (D n).Nonempty) ∧ ∀ᶠ n in atTop, p ∈ R.closure (D n) := by
  rw [joint_iff, viable_iff]
  refine and_congr_left' ⟨fun non n => ?_, fun non n => (non n).mono R.include_rows⟩
  obtain ⟨q, hq⟩ := non n
  obtain ⟨r, hr, _⟩ := hq ∅ (by simp [satisfies])
  exact ⟨r, hr⟩

end Reports

end Game

end Rati.LogicalInduction.Compact
