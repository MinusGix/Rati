/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactTicketsMass

/-!
# Exact capital on every finite collection of tickets

Restriction keeps the outside world where none of the selected
tickets pays. Each full finite language admits even a universal
market. What disappears in the limit is a uniform positive stake.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Tickets

open BooleanFrontier Announcement
open Announcement.Sublanguage (row pay menus)
open Announcement.Translation (Credit)
open Universal (Centered blockRisk blockRisk_pos)

variable {n k j w : ℕ} {c : ℚ} {F : Finset ℕ} {S : Set ℕ}

theorem prices (S : Set ℕ) : menus S posted = fun _ => {row S price} := by
  funext
  simp [menus, posted]

theorem center_iff (pos : 0 < c) :
    Centered Set.univ (pay (↑F) payout) (row (↑F) price) (c⁻¹ - 1) ↔
      c ≤ 1 ∧ ∀ j ∈ F, c ≤ price j := by
  constructor
  · intro h
    have bound (a : Gamble (↑F : Set ℕ) ℚ) (low : ∀ w, 0 ≤ value a (pay (↑F) payout w))
        (w : ℕ) : c * value a (pay (↑F) payout w) ≤ value a (row (↑F) price) := by
      have b := centered_iff.mp h a (fun v _ => low v) w trivial
      rwa [sub_add_cancel, le_inv_mul_iff₀ pos] at b
    constructor
    · simpa using bound (1, 0) (by simp) 0
    intro j hj
    let i : (↑F : Set ℕ) := ⟨j, hj⟩
    have b := bound (0, Finsupp.single i 1) (by
      intro w
      simpa [value, pay, row, i] using (unit w j).1) j
    simpa [value, pay, row, payout, i] using b
  rintro ⟨one, low⟩
  rcases F.eq_empty_or_nonempty with emp | live
  · subst F
    exact smaller (k := 0) (by simp) pos (by simpa [left] using one)
  obtain ⟨m, hm, top⟩ := F.exists_max_image id live
  exact smaller (k := m+1) (fun _ hj => Nat.lt_succ_of_le (top _ hj)) pos (low m hm)

theorem finite_iff (F : Finset ℕ) (n : ℕ) (pos : 0 < c) :
    (¬ Wins worlds (pay (↑F) payout) (menus (↑F) posted) n (c, 0)) ↔
      c ≤ 1 ∧ ∀ j ∈ F, c ≤ price j := by
  rw [prices, worlds, posted_iff pos, center_iff pos]

theorem prefix_iff (k n : ℕ) (pos : 0 < c) :
    (¬ Wins worlds (pay (↑(range k)) payout) (menus (↑(range k)) posted) n (c, 0)) ↔
      c ≤ left k := by
  rw [finite_iff _ _ pos]
  constructor
  · rintro ⟨one, low⟩
    cases k with
    | zero => simpa [left] using one
    | succ k => exact low k (mem_range.mpr (Nat.lt_succ_self k))
  intro h
  exact ⟨h.trans (pow_le_one₀ (by norm_num : (0:ℚ) ≤ 1 / 2) (by norm_num)),
    fun _ hj => h.trans (large (mem_range.mp hj))⟩

theorem finite_center (fin : S.Finite) :
    ∃ c : ℚ, 0 < c ∧ Centered Set.univ (pay S payout) (row S price) (c⁻¹ - 1) := by
  obtain ⟨k, big⟩ := fin.bddAbove
  exact ⟨_, left_pos (k+1), smaller (fun _ hj => Nat.lt_succ_of_le (big hj))
    (left_pos (k+1)) le_rfl⟩

theorem finite_safe (fin : S.Finite) :
    IsLogicalInductorStream worlds (pay S payout) Set.univ (fun _ => row S price) := by
  obtain ⟨_, _, center⟩ := finite_center fin
  exact Universal.constant_iff.mpr
    ⟨fun _ => center.finiteUpside, 0, _, fun _ _ => center⟩

theorem finite_joint (fin : S.Finite) :
    Panel.Joint worlds (pay S payout) (menus S posted) := by
  obtain ⟨c, pos, center⟩ := finite_center fin
  rw [prices]
  exact Translation.joint_credit_iff.mpr ⟨0, c, fun _ => Set.singleton_nonempty _,
    fun _ => center.finiteUpside, pos, (posted_iff pos).mpr center⟩

end Tickets

end Rati.LogicalInduction.Compact
