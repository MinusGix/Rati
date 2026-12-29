/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameAccess

/-!
# Trading through a chosen branch of a winning game

The incoming gamble is an endowment. Swapping it for a cheaper
one finances every subsequent order of the chosen continuation.
This version requires no common bound on the length of the play.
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

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

noncomputable def capital (eval : World → Φ → ℚ) (a : Gamble Φ ℚ)
    (z : Strategy Φ) (P : Market Φ ℚ) (t : ℕ) (w : World) :=
  value a (eval w) + worldProfit P eval (z P) w t

def Success (W : WorldStream World) (eval : World → Φ → ℚ)
    (n : ℕ) (a : Gamble Φ ℚ) (z : Strategy Φ) (P : Market Φ ℚ) :=
  ∃ t ≥ n, ∃ w ∈ W.atDay t, 1 < capital eval a z P t w

def Covers (mode : View Φ) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n i : ℕ) (a : Gamble Φ ℚ) (useRow : (Φ → ℚ) → Prop) :=
  ∃ z, Legal mode z ∧ Delayed i z ∧
    (∀ P : Market Φ ℚ, useRow (P n) → ∀ t ≥ n, ∀ w ∈ W.atDay t,
      0 ≤ capital eval a z P t w) ∧
    ∀ P : Market Φ ℚ, Panel.Fits D P → useRow (P n) → Success W eval n a z P

theorem starting (ok : Solvent W eval n b)
    (win : High W eval n b ∨ Covers mode W eval D (n + 1) (n + 1) b (fun _ => True)) :
    Covers mode W eval D n (n + 1) b (fun _ => True) := by
  rcases win with ⟨v, hv, high⟩ | next
  · refine ⟨_, Legal.zero, fun _ _ _ => rfl, fun _ _ t ht w hw => ?_,
      fun _ _ _ => ⟨n, le_rfl, v, hv, ?_⟩⟩
    · simpa [capital, worldProfit, dayProfit] using ok.later ht w hw
    simpa [capital, worldProfit, dayProfit] using high
  obtain ⟨z, legal, delay, low, high⟩ := next
  refine ⟨z, legal, delay, fun P _ t ht w hw => ?_, fun P fit _ => ?_⟩
  · rcases ht.eq_or_lt with rfl | later
    · rw [capital, Universal.quiet (delay P) (Nat.lt_succ_self _), add_zero]
      exact ok w hw
    exact low P trivial t later w hw
  obtain ⟨t, ht, hit⟩ := high P fit trivial
  exact ⟨t, (Nat.le_succ _).trans ht, hit⟩

theorem trade (a : Gamble Φ ℚ) (ok : Solvent W eval n b)
    (win : High W eval n b ∨ Covers mode W eval D (n + 1) (n + 1) b (fun _ => True)) :
    Covers mode W eval D n n a (fun p => value b p < value a p) := by
  obtain ⟨z, legal, off, low, high⟩ := starting ok win
  obtain ⟨s, idle, run⟩ := switch n eval a b .zero (fun _ _ => rfl)
  let y : Strategy Φ := fun P i => s.toTrader P i + z P i
  have eq (P : Market Φ ℚ) (t) (ht : n ≤ t) (w) :
      capital eval a y P t w =
        capital eval b z P t w + (value a (P n) - value b (P n)) := by
    have step := run P t ht w
    have zero : gain eval b .zero P t w = value b (eval w) := by
      simp [gain, worldProfit, dayProfit, ExprStrategy.zero, ExprStrategy.toTrader,
        DayStrategy.toPortfolio_zero]
    rw [zero, gain] at step
    simp only [capital, y, worldProfit_add]
    linarith only [step]
  refine ⟨y, (expression s).add legal, fun P i hi => ?_, fun P cheap t ht w hw => ?_,
    fun P fit cheap => ?_⟩
  · dsimp only [y]
    rw [idle.quiet P hi, off P i (Nat.lt_succ_of_lt hi), zero_add]
  · rw [eq P t ht]
    exact add_nonneg (low P trivial t ht w hw) (sub_nonneg.mpr cheap.le)
  obtain ⟨t, ht, w, hw, hit⟩ := high P fit trivial
  refine ⟨t, ht, w, hw, ?_⟩
  rw [eq P t ht]
  exact hit.trans_le (le_add_of_nonneg_right (sub_nonneg.mpr cheap.le))

end Game

end Rati.LogicalInduction.Compact
