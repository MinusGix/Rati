/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainScreen

/-!
# Bounding the finite coordinates of a bid

Each observed coordinate may have a price bound, a payoff bound,
or a bound obtained indirectly by screening other solvent books.
The market can answer in the original menu. Only its comparison
set is restricted, so no regularity of the screened boundary is needed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Chain

open Game (capital)
open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {E : ℕ → Set (Φ → ℚ)} {A B : Set (Φ → ℚ)}
  {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ} {f : Family Φ}

open Coverage (screen)
open Sublanguage (row order)

/-- Each finite panel becomes bounded after finitely many solvency tests. -/
def Screenable (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ F : Finset Φ, ∃ B, Screen s eval A B ∧
    ∀ j ∈ F, ∃ K : ℚ, ∀ p ∈ B, |p j| ≤ K

def EitherBound (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ j, (∃ K : ℚ, ∀ p ∈ A, |p j| ≤ K) ∨ ∃ K : ℚ, ∀ w ∈ s, |eval w j| ≤ K

theorem EitherBound.screenable (bound : EitherBound s eval A) : Screenable s eval A := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨A, .refl, by simp⟩
  | @insert j F _ ih =>
    obtain ⟨B, prev, small⟩ := ih
    rcases bound j with ⟨K, price⟩ | ⟨K, pay⟩
    · refine ⟨B, prev, ?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl | old
      · exact ⟨K, fun _ h => price _ (prev.subset h)⟩
      exact small k old
    obtain ⟨U, good, rfl⟩ := prev
    let g (t : ℚ) : Gamble Φ ℚ := (K, Finsupp.single j t)
    have eq t p : value (g t) p = K + t * p j := by
      change K + Universal.value p (Finsupp.single j t) = _
      rw [Universal.value_single]
    let V := insert (g 1) (insert (g (-1)) U)
    refine ⟨A ∩ screen V, ⟨V, ?_, rfl⟩, ?_⟩
    · intro a ha w hw
      rcases mem_insert.mp ha with rfl | h
      · rw [eq]
        linarith only [(abs_le.mp (pay w hw)).1]
      rcases mem_insert.mp h with rfl | old
      · rw [eq]
        linarith only [(abs_le.mp (pay w hw)).2]
      exact good a old w hw
    intro k hk
    rcases mem_insert.mp hk with rfl | old
    · refine ⟨K + 1, fun p fit => ?_⟩
      have l := fit.2 (g 1) (mem_insert_self ..)
      have r := fit.2 (g (-1)) (mem_insert_of_mem (mem_insert_self ..))
      rw [eq] at l r
      exact abs_le.mpr ⟨by linarith only [l], by linarith only [r]⟩
    obtain ⟨C, ok⟩ := small k old
    exact ⟨C, fun p fit => ok p ⟨fit.1, fun a ha =>
      fit.2 a (mem_insert_of_mem (mem_insert_of_mem ha))⟩⟩

theorem projected (sub : B ⊆ A) (mix : Mixtures.hull A id ⊆ Game.numeric A) (S : Set Φ) :
    Mixtures.hull (row S '' B) id ⊆ Game.numeric (row S '' A) := by
  classical
  rintro _ ⟨k, f, α, fit, dist, rfl⟩ F ε ep
  choose g hg eq using fit
  obtain ⟨p, hp, near⟩ := mix ⟨k, g, α, fun i => sub (hg i), dist, rfl⟩
    (F.image Subtype.val) ε ep
  refine ⟨row S p, Set.mem_image_of_mem _ hp, ?_⟩
  rw [← funext eq]
  exact fun j hj => near _ (mem_image_of_mem _ hj)

theorem Screenable.answer (bound : Screenable s eval A)
    (full : A.Nonempty) (mix : Mixtures.hull A id ⊆ Game.numeric A)
    (run : Bid Φ L) (pos : 0 < ε) :
    ∃ B, Screen s eval A B ∧ ∃ p ∈ A, ∀ r ∈ B, gain L p r ≤ ε := by
  obtain ⟨F, keep⟩ := Sublanguage.keep_finite run
  let S : Set Φ := ↑F
  have ok := keep S (Set.Subset.refl _)
  obtain ⟨B, pass, cap⟩ := bound F
  have small : Panel.Bounded (row S '' B) id := by
    intro j
    obtain ⟨K, hi⟩ := cap j j.property
    refine ⟨K, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hi r hr
  obtain ⟨_, ⟨p, hp, rfl⟩, good⟩ := Mixtures.clears small (full.image (row S))
    (projected pass.subset mix S) _ (Sublanguage.bid run S) ε pos
  refine ⟨B, pass, p, hp, fun r hr => ?_⟩
  have le := good _ (Set.mem_image_of_mem _ hr)
  simpa only [id_eq, order, ok.2 p, Sublanguage.cost (ok.1 p), gain] using le

end Chain

end Announcement

end Rati.LogicalInduction.Compact
