/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementEndpointBoundary
import Rati.LogicalInduction.CompactAnnouncementClosure

/-!
# Adding a price can change the exact game value at the boundary

Every finite certificate stays valid after numerical closure.
The missing half-price defends the exact critical stake forever.
The cut of smaller stakes is unchanged.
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

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

variable {T : Finset World} {B : Finset (Gamble Φ ℚ)} {k l : ℕ}
  {X Y : ℕ → Gamble Φ ℚ → Prop}

namespace Endpoint

theorem price (n) : pay (1 / 2) ∈ closure menus n := by
  intro F ε pos
  let d := min ε (1 / 4)
  have lo := lt_min pos (by norm_num : (0:ℚ) < 1 / 4)
  have hi := min_le_right ε (1 / 4)
  refine ⟨pay (1 / 2 - d), ⟨?_, ?_⟩, fun j _ => ?_⟩
  · change 0 < 1 / 2 - d
    unfold d
    linarith only [hi]
  · exact sub_lt_self _ lo
  rw [pay, pay, sub_sub_cancel, abs_of_pos lo]
  exact min_le_left ..

theorem defend_critical (n) : ¬ Wins worlds pay (closure menus) n (1 / 4, 0) := by
  refine defend_forever (p := pay (1 / 2)) (c := 1 / 4) (by norm_num) (by simp)
    fun i _ => ⟨price i, fun _ sol _ hw => bound ?_ le_rfl sol hw⟩
  linarith only [below i]

theorem closed_iff (n) : Wins worlds pay (closure menus) n (c, 0) ↔ 1 / 4 < c := by
  constructor
  · intro win
    by_contra! le
    exact defend_critical n (win.more (by intro _ _; simpa using le))
  intro lt
  obtain ⟨_, hit⟩ := (certificate_iff n).mpr lt
  exact (certificate_closure_iff.mpr hit).within.wins

end Endpoint

end Announcement

end Rati.LogicalInduction.Compact
