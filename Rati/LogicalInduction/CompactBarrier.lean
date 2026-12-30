/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanel
import Rati.LogicalInduction.UniversalFixed

/-!
# A capital bound depending on the current prices

A barrier assigns an upper bound to each permitted row. At a
reachable row any nonnegative gamble worth at most that bound can
be moved to an allowed next row within the next bound. Extra cash
preserves slack, so small new accounts can enter as time passes.

The one-step test concerns a single gamble. It does not inspect
the program or continuity of any trader.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Barrier

open BooleanFrontier
open Universal (Centered)

abbrev Family (Φ : Type*) := ℕ → Market Φ ℚ → Trader Φ ℚ

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}


/-- Positivity and a uniform comparison to every attainable mark. -/
structure Interior (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (K : ℚ) : Prop where
  live : ∀ n, (W.atDay n).Nonempty
  nn : 0 ≤ K
  center : ∀ n, ∀ p ∈ D n, Centered (W.atDay n) eval p K

def Solvent (W : WorldStream World) (eval : World → Φ → ℚ) (n : ℕ)
    (a : Gamble Φ ℚ) := ∀ w ∈ W.atDay n, 0 ≤ value a (eval w)

/-- The bound can be negative on unreachable rows. -/
structure Certificate (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (b : ℕ → (Φ → ℚ) → ℚ) : Prop where
  limit : ∀ n, ∀ p ∈ D n, b n p ≤ 1
  start : ∃ p ∈ D 0, 1/2 ≤ b 0 p
  step : ∀ n, ∀ p ∈ D n, ∀ a, Solvent W eval n a → value a p ≤ b n p →
    ∃ r ∈ D (n+1), value a r ≤ b (n+1) r

theorem Solvent.later (ok : Solvent W eval n a) (late : n ≤ i) : Solvent W eval i a :=
  fun w hw => ok w (W.anti late hw)

theorem Interior.compare (h : Interior W eval D K) (inside : p ∈ D n)
    (ok : Solvent W eval n a) (w) (hw : w ∈ W.atDay n) :
    value a (eval w) ≤ (K+1) * value a p :=
  centered_iff.mp (h.center n p inside) a ok w hw

theorem Interior.quote (h : Interior W eval D K) (inside : p ∈ D n)
    (ok : Solvent W eval n a) : 0 ≤ value a p := by
  obtain ⟨w, hw⟩ := h.live n
  have nn := (ok w hw).trans (h.compare inside ok w hw)
  exact nonneg_of_mul_nonneg_right nn (by linarith only [h.nn])

variable {b : ℕ → (Φ → ℚ) → ℚ}

theorem Certificate.slack (c : Certificate W eval D b) (inside : p ∈ D n)
    (ok : Solvent W eval n a) (room : value a p ≤ b n p) :
    ∃ r ∈ D (n+1), value a r - b (n+1) r ≤ value a p - b n p := by
  let cash : Gamble Φ ℚ := (b n p - value a p, 0)
  have paid : Solvent W eval n (a + cash) := by
    intro w hw
    rw [value_add, value_cash]
    exact add_nonneg (ok w hw) (sub_nonneg.mpr room)
  have fill : value (a + cash) p ≤ b n p := by
    rw [value_add, value_cash, add_sub_cancel]
  obtain ⟨r, fit, le⟩ := c.step n p inside _ paid fill
  rw [value_add, value_cash] at le
  exact ⟨r, fit, by linarith only [le]⟩

/-- The rule can be chosen before being told a list of traders. -/
abbrev Rule (Φ : Type*) := ℕ → (Φ → ℚ) → Gamble Φ ℚ → (Φ → ℚ)

def Admits (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (b : ℕ → (Φ → ℚ) → ℚ) (r : Rule Φ) :=
  ∀ n p a, p ∈ D n → Solvent W eval n a → value a p ≤ b n p →
    r n p a ∈ D (n+1) ∧ value a (r n p a) - b (n+1) (r n p a) ≤ value a p - b n p

theorem Certificate.rule (c : Certificate W eval D b) : ∃ r, Admits W eval D b r := by
  have per (n p a) : ∃ z, p ∈ D n → Solvent W eval n a → value a p ≤ b n p →
      z ∈ D (n+1) ∧ value a z - b (n+1) z ≤ value a p - b n p := by
    by_cases ok : p ∈ D n ∧ Solvent W eval n a ∧ value a p ≤ b n p
    · obtain ⟨z, fit, step⟩ := c.slack ok.1 ok.2.1 ok.2.2
      exact ⟨z, fun _ _ _ => ⟨fit, step⟩⟩
    exact ⟨0, fun h w le => (ok ⟨h, w, le⟩).elim⟩
  choose r step using per
  exact ⟨r, step⟩

end Barrier

end Rati.LogicalInduction.Compact
