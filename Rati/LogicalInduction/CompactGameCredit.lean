/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameFinite

/-!
# How much capital is safe at each quote?

The game can discard the entire incoming position once its value
at the selected price is known. A collection of admissible capital
levels, one per date and quote, is an exact certificate. Levels are
rational cuts, so no completeness assumption is needed.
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

abbrev Credit (Φ : Type*) := ℕ → (Φ → ℚ) → Set ℚ

/-- An allowed capital level suffices for every strictly cheaper
solvent trade. The next quote may depend on the trade. -/
def Stable (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (L : Credit Φ) : Prop :=
  ∀ i, ∀ p ∈ D i, ∀ c ∈ L i p, ∀ b, Solvent W eval i b → value b p < c →
    (∀ w ∈ W.atDay i, value b (eval w) ≤ 1) ∧
      ∃ r ∈ D (i + 1), value b r ∈ L (i + 1) r

def credit (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) : Credit Φ :=
  fun i p => {c | Defends W eval D i (c, 0) p}

variable {L : Credit Φ}

theorem swap :
    Defends W eval D n a p ↔ value a p ∈ credit W eval D n p := by
  simp only [credit, Set.mem_ofPred_eq, Defends, value_cash]

theorem stable (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) : Stable W eval D (credit W eval D) := by
  intro i p _ c h b ok lt
  obtain ⟨low, no⟩ := h.2 b ok (by rw [value_cash]; exact lt)
  obtain ⟨r, hr⟩ := exists_defense W eval D
  exact ⟨low, r _ b, (hr _ _ no).1, swap.mp (hr _ _ no)⟩

theorem Stable.safe (step : Stable W eval D L)
    (fit : p ∈ D n) (ok : value a p ∈ L n p) : ¬ Wins W eval D n a := by
  intro bad
  apply bad (fun i b => ∀ q ∈ D i, value b q ∉ L i q) _ p fit ok
  intro i b turn q hq inside
  obtain ⟨x, sol, cheap, win⟩ := turn q hq
  obtain ⟨low, r, hr, hit⟩ := step i q hq _ inside x sol cheap
  rcases win with ⟨w, hw, high⟩ | later
  · exact (low w hw).not_gt high
  exact later r hr hit

theorem Stable.maximal (step : Stable W eval D L)
    (fit : p ∈ D n) : L n p ⊆ credit W eval D n p := by
  intro d hd
  refine ⟨fit, fun b sol cheap => ?_⟩
  rw [value_cash] at cheap
  obtain ⟨low, r, hr, hit⟩ := step n p fit d hd b sol cheap
  exact ⟨low, step.safe hr hit⟩

theorem credit_iff : ¬ Wins W eval D n a ↔
    ∃ p ∈ D n, value a p ∈ credit W eval D n p := by
  obtain ⟨r, hr⟩ := exists_defense W eval D
  exact ⟨fun h => ⟨r n a, (hr _ _ h).1, swap.mp (hr _ _ h)⟩,
    fun ⟨_, fit, ok⟩ => (stable W eval D).safe fit ok⟩

theorem levels (fit : p ∈ D n) :
    c ∈ credit W eval D n p ↔ ∀ d < c, d ∈ credit W eval D n p := by
  constructor
  · intro h d le
    refine ⟨fit, fun b sol cheap => h.2 b sol ?_⟩
    rw [value_cash] at cheap ⊢
    exact cheap.trans le
  intro h
  refine ⟨fit, fun b sol cheap => ?_⟩
  rw [value_cash] at cheap
  obtain ⟨d, left, right⟩ := exists_between cheap
  exact (h d right).2 b sol (by rw [value_cash]; exact left)

variable {B : ℕ → (Φ → ℚ) → ℚ}

theorem from_barrier (bound : Barrier.Certificate W eval D B)
    (h : Barrier.Interior W eval D K) :
    Stable W eval D (fun i p => {c | (K + 1) * c ≤ B i p}) := by
  intro i p fit c room b sol cheap
  have pos : 0 < K + 1 := by linarith only [h.nn]
  have le := (mul_le_mul_of_nonneg_left cheap.le pos.le).trans room
  have scaled : Solvent W eval i ((K + 1) • b) := by
    intro w hw
    rw [value_scale]
    exact mul_nonneg pos.le (sol w hw)
  obtain ⟨r, hr, ok⟩ := bound.step i p fit _ scaled (by rw [value_scale]; exact le)
  rw [value_scale] at ok
  exact ⟨fun w hw => (h.compare fit sol w hw).trans (le.trans (bound.limit i p fit)),
    r, hr, ok⟩

theorem stake (bound : Barrier.Certificate W eval D B) (h : Barrier.Interior W eval D K)
    (small : (K + 1) * c ≤ 1 / 2) : ¬ Wins W eval D 0 (c, 0) := by
  obtain ⟨p, fit, room⟩ := bound.start
  apply (from_barrier bound h).safe fit
  rw [value_cash]
  exact small.trans room

theorem viable_iff_stable :
    Viable W eval D ↔ (∀ n, (D n).Nonempty) ∧
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
      ∃ L, Stable W eval D L ∧ ∃ n, ∃ p ∈ D n, ∃ c ∈ L n p, 0 < c := by
  constructor
  · rintro ⟨filled, caps, n, c, cp, no⟩
    obtain ⟨p, fit, ok⟩ := credit_iff.mp no
    rw [value_cash] at ok
    exact ⟨filled, caps, _, stable W eval D, n, p, fit, c, ok, cp⟩
  rintro ⟨filled, caps, _, step, n, p, fit, c, ok, cp⟩
  exact ⟨filled, caps, n, c, cp, step.safe fit (by rw [value_cash]; exact ok)⟩

end Game

end Rati.LogicalInduction.Compact
