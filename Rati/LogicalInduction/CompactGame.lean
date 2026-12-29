/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBarrierPlay
import Rati.LogicalInduction.CompactPanelUniversal

/-!
# A game for testing the price menus

At a given row the trader may replace the incoming gamble with
any solvent gamble costing strictly less. An affordable live mark
above one wins. Otherwise the new gamble is taken to the next
day. The market wins by avoiding this outcome indefinitely.

The winning predicate is the least class closed under the turn
rule. On closed grids every winning strategy can be compressed
to a finite tree.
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


def High (W : WorldStream World) (eval : World → Φ → ℚ) (n : ℕ)
    (a : Gamble Φ ℚ) : Prop := ∃ w ∈ W.atDay n, 1 < value a (eval w)

def Turn (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (X : ℕ → Gamble Φ ℚ → Prop) (n : ℕ) (a : Gamble Φ ℚ) : Prop :=
  ∀ p ∈ D n, ∃ b, Solvent W eval n b ∧ value b p < value a p ∧
    (High W eval n b ∨ X (n+1) b)

def Wins (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (a : Gamble Φ ℚ) : Prop :=
  ∀ X : ℕ → Gamble Φ ℚ → Prop, (∀ i b, Turn W eval D X i b → X i b) → X n a

theorem Wins.play (h : Turn W eval D (Wins W eval D) n a) :
    Wins W eval D n a := by
  intro X step
  refine step n a fun p hp => ?_
  obtain ⟨b, safe, price, win⟩ := h p hp
  exact ⟨b, safe, price, win.imp_right fun next => next X step⟩

/-- A price is defensible at a position if every cheaper, solvent
continuation has bounded marks today and can be defended tomorrow. -/
def Defends (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (a : Gamble Φ ℚ) (p : Φ → ℚ) :=
  p ∈ D n ∧ ∀ b, Solvent W eval n b → value b p < value a p →
    (∀ w ∈ W.atDay n, value b (eval w) ≤ 1) ∧ ¬ Wins W eval D (n+1) b

abbrev Rule (Φ : Type*) := ℕ → Gamble Φ ℚ → (Φ → ℚ)

def Defense (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (r : Rule Φ) :=
  ∀ n a, ¬ Wins W eval D n a → Defends W eval D n a (r n a)

theorem exists_defense (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) : ∃ r, Defense W eval D r := by
  have per (n a) : ∃ p, ¬ Wins W eval D n a → Defends W eval D n a p := by
    by_cases win : Wins W eval D n a
    · exact ⟨0, fun no => (no win).elim⟩
    have fail : ¬ Turn W eval D (Wins W eval D) n a := mt Wins.play win
    unfold Turn High at fail
    push Not at fail
    obtain ⟨p, hit, ok⟩ := fail
    exact ⟨p, fun _ => ⟨hit, ok⟩⟩
  choose r ok using per
  exact ⟨r, ok⟩

/-- Positivity is forced by the game. A negative quote on any
solvent gamble would immediately fund a cash payoff above one. -/
theorem Defends.nonneg (h : Defends W eval D n a p) (live : (W.atDay n).Nonempty)
    {b : Gamble Φ ℚ} (safe : Solvent W eval n b) : 0 ≤ value b p := by
  by_contra! neg
  let C := |value a p| + 3
  let t := C / (-value b p)
  have tp : 0 < t := div_pos (by unfold C; positivity) (neg_pos.mpr neg)
  let z : Gamble Φ ℚ := (2, 0) + t • b
  have high (w) (hw : w ∈ W.atDay n) : 2 ≤ value z (eval w) := by
    unfold z
    rw [value_add, value_cash, value_scale]
    exact le_add_of_nonneg_right (mul_nonneg tp.le (safe w hw))
  have cost : value z p < value a p := by
    have paid : t * (-value b p) = C := div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    unfold z
    rw [value_add, value_cash, value_scale]
    unfold C at paid
    linarith only [paid, neg_le_abs (value a p)]
  obtain ⟨w, hw⟩ := live
  have cap := (h.2 z (fun v hv => le_trans (by norm_num) (high v hv)) cost).1 w hw
  linarith only [cap, high w hw]

/-- A finite initial segment is allowed. Each individual date
still needs a menu and the local ceiling condition. -/
def Viable (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  (∀ n, (D n).Nonempty) ∧ (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
    ∃ n, ∃ c : ℚ, 0 < c ∧ ¬ Wins W eval D n (c, 0)

end Game

end Rati.LogicalInduction.Compact
