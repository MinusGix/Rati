/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameUnit
import Rati.LogicalInduction.CompactAnnouncementLanguageCore
import Rati.LogicalInduction.CompactAnnouncementPosted
import Rati.LogicalInduction.CompactAnnouncementBinary

/-!
# One winning ticket and infinitely many fair prices

World j pays one on ticket j and zero on all others. No world
is ever removed. The fixed price of ticket j is 2 to the power
minus j minus one. Every world has positive mass, but these
masses have no common positive lower bound.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Tickets

open BooleanFrontier Announcement
open Announcement.Sublanguage (row pay menus)
open Announcement.Translation (Credit)
open Universal (Centered blockRisk blockRisk_pos)

variable {n k j w : ℕ} {c : ℚ} {F : Finset ℕ} {S : Set ℕ}

def worlds : WorldStream ℕ := .const Set.univ

def payout (w j : ℕ) : ℚ := if w = j then 1 else 0

def price (j : ℕ) : ℚ := blockRisk j

def posted (_ : ℕ) := ({price} : Set (ℕ → ℚ))

theorem unit (w) : payout w ∈ box ℕ := by
  intro j
  unfold payout
  split <;> norm_num

theorem products (n) : Products (payout '' worlds.atDay n) := by
  intro i j
  by_cases same : i = j
  · subst i
    refine (Replicates.coord j).congr ?_
    rintro _ ⟨w, _, rfl⟩
    unfold payout
    split <;> simp
  refine (Replicates.const 0).congr ?_
  rintro _ ⟨w, _, rfl⟩
  by_cases eq : w = i
  · simp [payout, eq, same]
  simp [payout, eq]

theorem pack (n) : Packs (payout '' worlds.atDay n) := by
  apply (products n).packs
  intro j
  refine ⟨1, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  rw [abs_of_nonneg (unit w j).1]
  exact (unit w j).2

theorem many (n) : (payout '' worlds.atDay n).Infinite := by
  have inject : Function.Injective payout := by
    intro i j eq
    by_contra ne
    have bad := congrFun eq j
    simp [payout, ne] at bad
  change (payout '' Set.univ).Infinite
  rw [Set.image_univ]
  exact Set.infinite_range_of_injective inject

theorem no_posted : ¬ Panel.Joint worlds payout posted := by
  intro h
  obtain ⟨n, c, _, _, pos, safe⟩ := Translation.joint_credit_iff.mp h
  have center := (posted_iff (p := price) (s := Set.univ) pos).mp safe
  exact many n (finite_of_centered center (pack n))

theorem posted_attack :
    ∃ z, Program z ∧ Game.Funded worlds payout z ∧ Forces worlds payout posted z :=
  deadline_iff.mpr no_posted

theorem free_price : Panel.Joint worlds payout (fun _ => box ℕ) ∧
    ∃ z, Game.Legal (Game.Reports.plain ℕ).view z ∧ Game.Funded worlds payout z ∧
      Game.Defeats worlds payout (fun _ => box ℕ) z :=
  Game.separates (fun w _ => unit w) pack many

theorem free_threshold (n) (pos : 0 < c) :
    (¬ Wins worlds payout (fun _ => box ℕ) n (c, 0)) ↔ c < 1 := by
  refine ⟨fun ok => lt_of_not_ge fun high => ?_,
    fun lt => (box_credit (W := worlds) (eval := payout) (fun w _ => unit w) n pos lt).2.2.2⟩
  have exactOne : ¬ Wins worlds payout (fun _ => box ℕ) n (1, 0) :=
    fun hit => ok (hit.more fun _ _ => by simpa using high)
  have agree := (UnitStake.box_iff (W := worlds) (eval := payout) (n := n)
    (fun w _ => unit w)).mp exactOne 0 trivial 1 trivial
  have bad := congrFun agree 0
  simp [payout] at bad

end Tickets

end Rati.LogicalInduction.Compact
