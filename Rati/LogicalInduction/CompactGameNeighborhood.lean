/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameThreshold
import Rati.LogicalInduction.CompactGameApproximate

/-!
# Reading a neighborhood in terms of coordinates

Finite strict comparisons give exactly finite-precision price
observations. For each finite set of named questions restrict to
rows with exactly the same answers, then test numerical proximity
in those rows. Neither claim nor answer cardinality matters.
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

def agree (R : Reports Φ I X) (p : Φ → ℚ) (J : Finset I) : Set (Φ → ℚ) :=
  {r | ∀ j ∈ J, R.ask j r = R.ask j p}

theorem price_filter (near : p ∈ numeric A) :
    ∃ v, Approaches v p ∧ ∀ᶠ r in v, r ∈ A := by
  obtain ⟨v, fit, trials⟩ := (Known.test_of_numeric near one_pos).filter
  have close (a : Gamble Φ ℚ) {d : ℚ} (pos : 0 < d) :
      ∀ᶠ r in v, |value a r - value a p| ≤ d := by
    have flat : Universal.Spread Set.univ (Known.pay p) a.2 d :=
      fun _ _ _ _ => by simpa [Known.pay] using pos.le
    refine (trials.price pos flat).mono fun r h => ?_
    change |a.1 + Universal.value r a.2 - (a.1 + Universal.value p a.2)| ≤ d
    rwa [add_sub_add_left_eq_sub, ← one_mul d]
  refine ⟨v, fun a b cheap => ?_, fit⟩
  have pos := div_pos (sub_pos.mpr cheap) (by norm_num : (0 : ℚ) < 3)
  refine ((close a pos).and (close b pos)).mono fun r h => ?_
  linarith only [(abs_le.mp h.1).2, (abs_le.mp h.2).1, cheap]

def mentions (x : Fact Φ I X) : Finset I :=
  match x with
  | .inl _ => ∅
  | .inr (i, _) => {i}

theorem neighborhood : p ∈ R.closure A ↔
    ∀ J : Finset I, p ∈ numeric (A ∩ R.agree p J) := by
  classical
  constructor
  · intro inside J F ε pos
    obtain ⟨v, lim, fit⟩ := closure_iff.mp inside
    have seen : ∀ᶠ r in v, r ∈ R.agree p J :=
      (eventually_all_finset _).mpr fun j _ => lim.1 j
    have prices : ∀ᶠ (r : Φ → ℚ) in v, ∀ j ∈ F, |p j - r j| ≤ ε := by
      refine (eventually_all_finset _).mpr fun j _ => ?_
      simpa only [Universal.value_single, one_mul] using
        lim.2.affine (Finsupp.single j 1) pos
    exact ((fit.and seen).and prices).exists
  intro hit S pass
  obtain ⟨v, lim, fit⟩ := price_filter (hit (S.biUnion mentions))
  have ok : ∀ᶠ r in v, R.satisfies r S := by
    apply (eventually_all_finset _).mpr
    rintro (⟨a, b⟩ | ⟨j, y⟩) mem
    · exact lim a b (pass _ mem)
    have inside : j ∈ S.biUnion mentions :=
      mem_biUnion.mpr ⟨_, mem, mem_singleton_self _⟩
    exact fit.mono fun r h => (h.2 j inside).trans (pass _ mem)
  obtain ⟨q, hq, good⟩ := (fit.and ok).exists
  exact ⟨q, hq.1, good⟩

theorem finite_report_iff {J Y : Type*} {B : Reports Φ J Y} :
    R.Determines B ↔ ∀ p j, ∃ L : Finset I, ∃ F : Finset Φ, ∃ ε : ℚ, 0 < ε ∧
      ∀ r ∈ R.agree p L, (∀ i ∈ F, |p i - r i| ≤ ε) → B.ask j r = B.ask j p := by
  rw [determines_iff_separated]
  constructor
  · intro h p j
    by_contra! bad
    apply h p j
    refine neighborhood.mpr fun L F ε pos => ?_
    obtain ⟨r, ok, near, miss⟩ := bad L F ε pos
    exact ⟨r, ⟨miss, ok⟩, near⟩
  intro h p j hit
  obtain ⟨L, F, ε, pos, decide⟩ := h p j
  obtain ⟨r, ⟨miss, ok⟩, close⟩ := neighborhood.mp hit L F ε pos
  exact miss (decide r ok close)

end Reports

end Game

end Rati.LogicalInduction.Compact
