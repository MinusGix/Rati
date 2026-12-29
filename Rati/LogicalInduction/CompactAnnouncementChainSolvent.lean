/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainPolar

/-!
# Prices visible on solvent portfolios

Each row may be replaced by any row agreeing on all nonnegative
books. Both the open-loop test and the screened chain test respect
this replacement. A coordinate used as a signal by an expression
trader can distinguish the menus when regularity fails.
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

def Represents (W : WorldStream World) (eval : World → Φ → ℚ)
    (D E : ℕ → Set (Φ → ℚ)) :=
  ∀ i, ∀ p ∈ D i, ∃ r ∈ E i, ∀ a, Solvent W eval i a → value a p = value a r

theorem Represents.full (h : Represents W eval D E) (full : ∀ i, (D i).Nonempty) :
    ∀ i, (E i).Nonempty := by
  intro i
  obtain ⟨p, hp⟩ := full i
  obtain ⟨q, hq, _⟩ := h i p hp
  exact ⟨q, hq⟩

theorem Path.simulate (path : Path W eval E n a) (h : Represents W eval D E)
    (start : Solvent W eval n a) : Path W eval D n a := by
  have affordable i a b (sa : Solvent W eval i a) (sb : Solvent W eval i b)
      (cheap : ∀ p ∈ E i, value b p ≤ value a p) : ∀ p ∈ D i, value b p ≤ value a p := by
    intro p hp
    obtain ⟨r, hr, same⟩ := h i p hp
    rw [same a sa, same b sb]
    exact cheap r hr
  induction path with
  | last sol cheap hit => exact .last sol (affordable _ _ _ start sol cheap) hit
  | next sol cheap _ ih =>
    exact .next sol (affordable _ _ _ start sol cheap) (ih (sol.later (Nat.le_succ _)))

theorem Represents.screen {G : ℕ → Set (Φ → ℚ)} (h : Represents W eval D E)
    (valid : Trim W eval E G) :
    ∃ F, Trim W eval D F ∧ Represents W eval F G := by
  choose U low same using valid
  refine ⟨fun i => D i ∩ Coverage.screen (U i), fun i => ⟨_, low i, rfl⟩, ?_⟩
  intro i p hp
  obtain ⟨r, hr, mark⟩ := h i p hp.1
  refine ⟨r, ?_, mark⟩
  rw [same]
  exact ⟨hr, fun a ha => (hp.2 a ha).trans_eq (mark a (low i a ha))⟩

theorem OpenLoop.replace (ok : OpenLoop W eval D) (h : Represents W eval D E) :
    OpenLoop W eval E := by
  obtain ⟨full, cap, n, c, pos, stop⟩ := test_of_open ok
  exact Test.openLoop ⟨h.full full, cap, n, c, pos, fun path =>
    stop (path.simulate h (fun _ _ => by simpa using pos.le))⟩

theorem ScreenTest.replace (ok : ScreenTest W eval D) (h : Represents W eval D E) :
    ScreenTest W eval E := by
  obtain ⟨full, cap, n, c, pos, stop⟩ := ok
  refine ⟨h.full full, cap, n, c, pos, ?_⟩
  rintro ⟨G, valid, path⟩
  obtain ⟨F, pass, agree⟩ := h.screen valid
  exact stop ⟨F, pass, path.simulate agree (fun _ _ => by simpa using pos.le)⟩

theorem joint_replace (ok : Panel.Joint W eval D) (h : Represents W eval D E)
    (reg : Regular W eval E n) : Panel.Joint W eval E :=
  ((screened_of_individual ok.individual).replace h).joint reg

end Chain

end Announcement

end Rati.LogicalInduction.Compact
