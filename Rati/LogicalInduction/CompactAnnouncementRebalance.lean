/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementFinite
import Rati.LogicalInduction.CompactAnnouncementGuard

/-!
# Finishing an announced trade from an existing position

A book with a positive reserve can buy a target whose price
is uniformly below the book's value at every allowed row.
An expression safeguards the trade at all other prices.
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

theorem rebalance (cap : FiniteUpside (W.atDay n) eval Set.univ)
    (cash : 0 < c) (room : ∀ w ∈ W.atDay n, c ≤ value a (eval w))
    (pos : 0 < d) (afford : ∀ p ∈ D n, value b p + d ≤ value a p)
    (low : Solvent W eval n b) (goal : ∃ w ∈ W.atDay n, 1 ≤ value b (eval w)) :
    Within W eval D 1 n a := by
  obtain ⟨w, hw, high⟩ := goal
  let e := min c d
  let g : Gamble Φ ℚ := (a.1 - e, a.2)
  let q := b.2 + -a.2
  have ep : 0 < e := lt_min cash pos
  have left (r : Φ → ℚ) : value g r = value a r - e := by
    change a.1 - e + Universal.value r a.2 = a.1 + Universal.value r a.2 - e
    ring
  have start : Solvent W eval n g := by
    intro v hv
    rw [left]
    exact sub_nonneg.mpr ((min_le_left ..).trans (room v hv))
  have change p r :
      value (next g p q) r = value b r + (value a p - value b p - e) := by
    rw [mark_next, left]
    simp only [q, Universal.value_add, Universal.value_neg]
    change a.1 + Universal.value r a.2 - e + _ =
      b.1 + Universal.value r b.2 + (a.1 + Universal.value p a.2 -
        (b.1 + Universal.value p b.2) - e)
    ring
  have enough p (fit : p ∈ D n) : 0 ≤ value a p - value b p - e := by
    unfold e
    linarith only [afford p fit, min_le_right c d]
  have agree p q' r : value (next a p q') r = value (next g p q') r + e := by
    rw [mark_next, mark_next, left]
    ring
  obtain ⟨L, bid, floor, keep⟩ := safeguard ⟨w, hw⟩ cap start (Bid.fixed q) ep 1
  rw [Within]
  refine ⟨L, bid, fun p v hv => ?_, fun p fit => .inl ?_⟩
  · rw [agree]
    exact neg_le_iff_add_nonneg.mp (floor p v hv)
  have good : Solvent W eval n (next g p q) := by
    intro v hv
    rw [change]
    exact add_nonneg (low v hv) (enough p fit)
  rcases keep p good with eq | ⟨v, hv, gt⟩
  · refine ⟨w, hw, ?_⟩
    rw [eq, agree, change]
    exact high.trans_lt
      ((le_add_of_nonneg_right (enough p fit)).trans_lt (lt_add_of_pos_right _ ep))
  refine ⟨v, hv, ?_⟩
  rw [agree]
  exact gt.trans (lt_add_of_pos_right _ ep)

end Announcement

end Rati.LogicalInduction.Compact
