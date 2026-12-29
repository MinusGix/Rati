/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExpiry
import Rati.LogicalInduction.CompactGameObservers

/-!
# A win outside every finite horizon

The market can fix one interior price for any predetermined
number of days. A trader can always wait for the selected
premium to expire. No positive stake is defensible forever.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game.Expiry

open BooleanFrontier
open Barrier (Solvent)
open Universal (Centered)

variable {n j k : ℕ} {p : ℕ → ℚ} {a : Gamble ℕ ℚ} {c : ℚ}

noncomputable def short (j : ℕ) : Gamble ℕ ℚ := (25 / 16, Finsupp.single (j + 1) (-1))

theorem short_value (j p) : value (short j) p = 25 / 16 - p (j + 1) := by
  change 25 / 16 + Universal.value p (Finsupp.single (j+1) (-1)) = _
  rw [Universal.value_single, neg_one_mul, sub_eq_add_neg]

theorem opportunity : Renews worlds pay menu (17 / 16) := by
  rintro n _ ⟨l, active, rfl⟩
  refine ⟨short l, ?_, ?_, l + 1, by omega, ?_⟩
  · intro w _
    rw [short_value]
    linarith only [(bounded_pay w (l+1)).2]
  · rw [short_value, premium]
    norm_num
  rintro _ ⟨k, late, rfl⟩
  rw [short_value, flat (by omega : k ≠ l)]
  norm_num

theorem lost (n) (pos : 0 < c) : Wins worlds pay menu n (c, 0) :=
  opportunity.wins (by norm_num) live pos n

theorem failure : ¬ Viable worlds pay menu :=
  opportunity.failure (by norm_num) live

theorem finite (n k) : ¬ Within worlds pay menu k n (1 / 4, 0) := by
  refine defend_window (p := price (n+k)) (K := 3) (fun i _ lt => ?_)
    (by norm_num) (by rw [value_cash]; norm_num)
  exact ⟨fits lt.le, interior (fits lt.le)⟩

theorem no_deadline (N : ℕ) :
    ∃ P, Panel.Fits menu P ∧ ∀ z, Funded worlds pay z →
      ∀ t ≤ N, ∀ w ∈ worlds.atDay t, worldProfit P pay (z P) w t ≤ 3 := by
  let P : Market ℕ ℚ := fun i => price (max i N)
  refine ⟨P, fun _ => fits (le_max_left ..), ?_⟩
  intro z fund t le
  exact profit_window (fun i early => congrArg price (max_eq_right (early.trans le)))
    (interior (fits le)) (fund P t)

end Game.Expiry

end Rati.LogicalInduction.Compact
