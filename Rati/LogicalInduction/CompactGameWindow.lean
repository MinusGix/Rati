/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameWait

/-!
# Static prices for a finite window

Keeping one interior price through a window prevents game wins
from small stakes. It also gives a common profit bound within the
window for any order schedule funded along that history.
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

open Universal (Centered)

theorem defend_window {k : ℕ} (inside : ∀ i, n ≤ i → i < n + k →
    p ∈ D i ∧ Centered (W.atDay i) eval p K)
    (pos : 0 < K + 1) (small : (K + 1) * value a p ≤ 1) :
    ¬ Within W eval D k n a := by
  induction k generalizing n a with
  | zero => exact fun h => (show False from h).elim
  | succ k ih =>
    intro hit
    rw [Within] at hit
    obtain ⟨fit, center⟩ := inside n le_rfl (by omega)
    obtain ⟨b, ok, cheap, win⟩ := hit p fit
    have room := (mul_le_mul_of_nonneg_left cheap.le pos.le).trans small
    rcases win with ⟨w, hw, high⟩ | later
    · exact high.not_ge ((centered_iff.mp center b ok w hw).trans room)
    exact ih (fun i le lt => inside i (by omega) (by omega)) room later

theorem profit_window (fixed : ∀ i ≤ n, P i = p)
    (center : Centered (W.atDay n) eval p K)
    (low : ∀ w ∈ W.atDay n, -1 ≤ worldProfit P eval T w n) :
    ∀ w ∈ W.atDay n, worldProfit P eval T w n ≤ K := by
  have eq (w) : worldProfit P eval T w n =
      portfolioProfit (fun _ => p) eval (∑ i ∈ range (n + 1), T i) w 0 := by
    rw [← Universal.const_profit]
    refine sum_congr rfl fun i hi => ?_
    simp only [dayProfit, Universal.profit_value, fixed i (Nat.le_of_lt_succ (mem_range.mp hi))]
  intro w hw
  rw [eq]
  exact center _ (fun v hv => by rw [← eq]; exact low v hv) w hw

end Game

end Rati.LogicalInduction.Compact
