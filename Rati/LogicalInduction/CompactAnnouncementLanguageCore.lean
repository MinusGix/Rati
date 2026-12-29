/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementLanguageCountable

/-!
# A countable sublanguage retaining the entire cash test

After the market problem has been specified, one countable set
of claims preserves all starting dates and all rational cash
stakes, as does every intermediate language containing it.
No common stake has to be supplied when testing all countable
sublanguages.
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

namespace Sublanguage

open Universal (value_congr)
open Game.Replay (Request)

variable {S R U : Set Φ} {F : Finset Φ}
  {x : (Φ → ℚ) → ℚ} {L : Request Φ} {q : Portfolio Φ ℚ}
  {T : Finset World} {B : Finset (Gamble Φ ℚ)} {k l : ℕ}

open Translation (Credit joint_credit_iff)

def SameCredit (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (S : Set Φ) :=
  ∀ n c, Credit W (pay S eval) (menus S D) n c ↔ Credit W eval D n c

theorem capture_credit (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) (c : ℚ) :
    ∃ U : Set Φ, U.Countable ∧ ∀ S ⊇ U,
      Credit W (pay S eval) (menus S D) n c → Credit W eval D n c := by
  by_cases cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ
  case neg =>
    have fail : ¬ ∀ F : Finset Φ, ∀ i,
        FiniteUpside (W.atDay i) (pay (F : Set Φ) eval) Set.univ :=
      fun h => cap fun i => local_cap fun F => h F i
    obtain ⟨F, bad⟩ := not_forall.mp fail
    exact ⟨F, F.countable_toSet, fun _ sub ok => (bad (down sub ok).2.1).elim⟩
  by_cases win : Wins W eval D n (c, 0)
  · obtain ⟨U, small, lift⟩ := countable_win win
    refine ⟨U, small, fun S sub ok => ?_⟩
    have hit := lift S sub
    rw [cut_cash] at hit
    exact (ok.2.2.2 hit).elim
  refine ⟨∅, Set.countable_empty, fun S _ h => ⟨fun i => ?_, cap, h.2.2.1, win⟩⟩
  obtain ⟨_, p, hp, _⟩ := h.1 i
  exact ⟨p, hp⟩

theorem countable_core (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :
    ∃ U : Set Φ, U.Countable ∧ ∀ S ⊇ U, SameCredit W eval D S := by
  choose A small capture using capture_credit W eval D
  refine ⟨⋃ n, ⋃ c, A n c, Set.countable_iUnion fun n =>
    Set.countable_iUnion (small n), fun S sub n c => ⟨?_, (interpret W eval D S).credit⟩⟩
  exact capture n c S (fun _ h => sub (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨c, h⟩⟩))

theorem SameCredit.joint (same : SameCredit W eval D S) :
    Panel.Joint W (pay S eval) (menus S D) ↔ Panel.Joint W eval D := by
  rw [joint_credit_iff, joint_credit_iff]
  exact exists_congr fun n => exists_congr (same n)

theorem countable_iff : Panel.Joint W eval D ↔
    ∀ S : Set Φ, S.Countable → Panel.Joint W (pay S eval) (menus S D) := by
  refine ⟨fun ok S _ => (interpret W eval D S).joint ok, fun all => ?_⟩
  obtain ⟨S, small, works⟩ := countable_core W eval D
  exact (works S (Set.Subset.refl _)).joint.mp (all S small)

theorem countable_failure (bad : ¬ Panel.Joint W eval D) :
    ∃ U : Set Φ, U.Countable ∧ ∀ S ⊇ U, ¬ Panel.Joint W (pay S eval) (menus S D) := by
  obtain ⟨U, small, same⟩ := countable_core W eval D
  exact ⟨U, small, fun S sub => mt (same S sub).joint.mp bad⟩

end Sublanguage

end Announcement

end Rati.LogicalInduction.Compact
