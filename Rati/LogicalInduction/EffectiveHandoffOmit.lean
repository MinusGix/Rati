/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffTheorem
import Rati.LogicalInduction.EffectiveCornerSeparation

/-!
# Removing a principal from the handoff family

Without the lead reader every remaining reader has a fixed finite
horizon. Without the current reader every remaining reader sees only
the reference quote. Each restriction allows a common safe market.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Reader

variable {h : ℕ → ℕ}

/-- The auxiliary horizons may grow without a common bound. -/
theorem omit_lead (many : Long h) (today : ∀ n, n ≤ h n) :
    ∃ P : Prices, UnitPrices P ∧ ∀ p : Person, p ≠ .lead →
      ¬ ExploitsStream stream payout P (run many p P) := by
  let helpers (k : ℕ) : Personal.Menu := ⟨length k, menu (bits many today (.helper k))⟩
  let current : Personal.Menu := ⟨0, menu (bits many today .current)⟩
  obtain ⟨P, prices, ls, rs⟩ := Personal.protects
    (Set.countable_range helpers) (Set.countable_singleton current)
  refine ⟨P, prices, fun p keep => ?_⟩
  cases p with
  | lead => exact (keep rfl).elim
  | current => exact rs _ ⟨current, rfl, rfl⟩
  | helper k => exact ls _ ⟨helpers k, ⟨k, rfl⟩, rfl⟩

/-- The one-leg result allows arbitrary destinations for all remaining
readers. Its input is a discount, so recover the quote before taking
the private digit. -/
theorem omit_current (many : Long h) (today : ∀ n, n ≤ h n) :
    ∃ P : Prices, UnitPrices P ∧ ∀ p : Person, p ≠ .current →
      ¬ ExploitsStream stream payout P (run many p P) := by
  let f (p : Person) := (bits many today p).choose
  have count := (Set.countable_range fun k => f (.helper k)).insert (f .lead)
  obtain ⟨P, prices, safe⟩ := Spread.one_leg cap base_unit fresh.zero survives full
    (fun _ => false) (fun n d => digit n (1 - d)) _ count
  refine ⟨P, prices, fun p keep => safe _ ⟨f p, ?_, ?_⟩⟩
  · cases p with
    | lead => exact .inl rfl
    | current => exact (keep rfl).elim
    | helper k => exact .inr ⟨k, rfl⟩
  have side : p.side = false := by cases p <;> first | rfl | contradiction
  funext n
  simp [Moving.execute, Spread.leg, f, bits, run, side, leg]

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
