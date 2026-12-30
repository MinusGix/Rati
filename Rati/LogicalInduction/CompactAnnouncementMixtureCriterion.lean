/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixtureError

/-!
# Defending every cash stake below one

A single-date test on every future menu is exact. Every rational
mixture of the live profiles must be approximable on every finite
panel. This also characterizes when every announced order can be
cleared to arbitrarily small error. Bounds are only on individual
live payoffs. The menus can be unbounded and arbitrarily linked.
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

namespace Mixtures

open Game.Replay (Request)
open Rati.Math.Sperner (InSimplex)

variable {A : Set (Φ → ℚ)} {L : Request Φ} {F : Finset Φ}
  {k : ℕ} {α β : Fin (k + 1) → ℚ} {u : Fin (k + 1) → Φ → ℚ}

def Complete (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  A.Nonempty ∧ hull s eval ⊆ Game.numeric A

def AlmostOne (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) :=
  ∀ c : ℚ, 0 < c → c < 1 → ¬ Wins W eval D n (c, 0)

def FirstDay (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) :=
  ∀ c : ℚ, 0 < c → c < 1 → ¬ Within W eval D 1 n (c, 0)

theorem FirstDay.complete (h : FirstDay W eval D n) (bounded : Panel.Bounded (W.atDay n) eval) :
    Complete (W.atDay n) eval (D n) := by
  constructor
  · by_contra empty
    apply h (1/2) (by norm_num) (by norm_num)
    rw [Within]
    refine ⟨_, .fixed 0, fun p w _ => ?_, fun p hp => (empty ⟨p, hp⟩).elim⟩
    rw [mark_next, value_cash, Universal.value_zero, Universal.value_zero]
    norm_num
  intro r mix
  by_contra miss
  obtain ⟨c, pos, lt, hit⟩ := missing bounded mix miss
  exact h c pos lt hit

theorem clears_first (clear : Clears (W.atDay n) eval (D n)) : FirstDay W eval D n := by
  intro c _ lt win
  rw [Within] at win
  obtain ⟨L, run, _, hit⟩ := win
  obtain ⟨p, fit, small⟩ := clear L run _ (sub_pos.mpr lt)
  rcases hit p fit with ⟨w, hw, gt⟩ | impossible
  · rw [mark_next, value_cash] at gt
    linarith only [small w hw, gt]
  exact (show False from impossible).elim

theorem clears_iff (bounded : Panel.Bounded s eval) :
    Clears s eval A ↔ Complete s eval A :=
  ⟨fun h => (clears_first (W := .const s) (D := fun _ => A) (n := 0) h).complete bounded,
    fun h => clears bounded h.1 h.2⟩

theorem first_iff (bounded : Panel.Bounded (W.atDay n) eval) :
    FirstDay W eval D n ↔ Complete (W.atDay n) eval (D n) :=
  ⟨fun ok => ok.complete bounded, fun h => clears_first ((clears_iff bounded).mpr h)⟩

theorem AlmostOne.later (ok : AlmostOne W eval D n) (le : n ≤ m) :
    AlmostOne W eval D m :=
  fun c pos lt => start_later (ok c pos lt) pos le

theorem AlmostOne.first (ok : AlmostOne W eval D n) : FirstDay W eval D n :=
  fun c pos lt win => ok c pos lt win.wins

theorem almost_of_clears (all : ∀ i ≥ n, Clears (W.atDay i) eval (D i)) :
    AlmostOne W eval D n :=
  fun _ _ lt => Clears.defend all lt fun _ _ => by simp

theorem almost_iff (bounded : Panel.Bounded (W.atDay n) eval) :
    AlmostOne W eval D n ↔ ∀ i ≥ n, Complete (W.atDay i) eval (D i) := by
  have after (i) (le : n ≤ i) : Panel.Bounded (W.atDay i) eval := by
    intro j
    obtain ⟨M, cap⟩ := bounded j
    exact ⟨M, fun w hw => cap w (W.anti le hw)⟩
  exact ⟨fun ok _ le => (ok.later le).first.complete (after _ le),
    fun tests => almost_of_clears fun i le => (clears_iff (after i le)).mpr (tests i le)⟩

theorem horizon_iff (bounded : Panel.Bounded (W.atDay n) eval) :
    AlmostOne W eval D n ↔ ∀ i ≥ n, FirstDay W eval D i := by
  rw [almost_iff bounded]
  refine forall_congr' fun i => forall_congr' fun le => (first_iff ?_).symm
  intro j
  obtain ⟨M, cap⟩ := bounded j
  exact ⟨M, fun w hw => cap w (W.anti le hw)⟩

end Mixtures

end Announcement

end Rati.LogicalInduction.Compact
