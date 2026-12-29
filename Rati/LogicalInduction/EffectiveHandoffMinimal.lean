/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOmitBound
import Rati.LogicalInduction.EffectiveHandoffEscape
import Rati.LogicalInduction.EffectiveHandoffCeilingBound

/-!
# Every single member is essential

One countably infinite family of one-bit policies defeats every unit
market. Remove any one member and one market bounds all the remaining
profit marks by a common constant. That market is exploited by the
removed member alone. The policies never change between the tests.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)
variable {S : Set Person}

instance : Infinite Person := Infinite.of_injective Person.helper (by
  intro i j same
  exact Person.helper.inj same)

instance : Countable Person := by
  let label : Option (Option ℕ) → Person
    | none => .lead
    | some none => .current
    | some (some i) => .helper i
  apply Function.Surjective.countable (f := label)
  rintro (_ | _ | i)
  · exact ⟨none, rfl⟩
  · exact ⟨some none, rfl⟩
  exact ⟨some (some i), rfl⟩

abbrev Family (h : ℕ → ℕ) := (p : Person) → Mixed.Bits (p.calendar h)

structure Irreducible (f : Family h) : Prop where
  floor : ∀ P, UnitPrices P → ∀ p n w, w ∈ stream.atDay n →
    -1 ≤ worldProfit P payout ((f p).run id p.side P) w n
  win : ∀ P, UnitPrices P → ∃ p, ExploitsStream stream payout P ((f p).run id p.side P)
  except : ∀ q, ∃ (P : Prices) (B : ℚ), UnitPrices P ∧ ∀ p, p ≠ q →
    ∀ n w, w ∈ stream.atDay n → worldProfit P payout ((f p).run id p.side P) w n ≤ B

def Minimal (h : ℕ → ℕ) := ∃ f : Family h, Irreducible f

variable {f : Family h}

theorem Irreducible.alone (minimal : Irreducible f) (q : Person) :
    ∃ P : Prices, UnitPrices P ∧ ∀ p, ExploitsStream stream payout P
      ((f p).run id p.side P) ↔ p = q := by
  obtain ⟨P, B, prices, bound⟩ := minimal.except q
  have only (p) (win : ExploitsStream stream payout P ((f p).run id p.side P)) : p = q := by
    by_contra ne
    obtain ⟨n, w, live, gain⟩ := win.2 B
    exact gain.not_ge (bound p ne n w live)
  obtain ⟨p, win⟩ := minimal.win P prices
  obtain rfl := only p win
  exact ⟨P, prices, fun a => ⟨only a, fun eq => eq.symm ▸ win⟩⟩

theorem Irreducible.protected_iff (minimal : Irreducible f) :
    (∃ P : Prices, UnitPrices P ∧ ∀ p ∈ S,
      ¬ ExploitsStream stream payout P ((f p).run id p.side P)) ↔ S ≠ Set.univ := by
  constructor
  · rintro ⟨P, prices, safe⟩ rfl
    obtain ⟨p, win⟩ := minimal.win P prices
    exact safe p trivial win
  intro proper
  obtain ⟨q, out⟩ := not_forall.mp (mt Set.eq_univ_of_forall proper)
  obtain ⟨P, prices, only⟩ := minimal.alone q
  exact ⟨P, prices, fun p hp win => out ((only p).mp win ▸ hp)⟩

theorem Irreducible.finite (minimal : Irreducible f) (small : S.Finite) :
    ∃ P : Prices, UnitPrices P ∧ ∀ p ∈ S,
      ¬ ExploitsStream stream payout P ((f p).run id p.side P) :=
  minimal.protected_iff.mpr fun eq => Set.infinite_univ (eq ▸ small)

theorem irreducible (today : ∀ n, n ≤ h n) : Irreducible (bits many today) := by
  constructor
  · exact fun _ prices p _ _ live => solvent many prices p live
  · exact fun _ prices => winner many prices
  intro q
  simp only [bits_run]
  cases q with
  | lead => exact omit_lead_bound many
  | current => exact omit_current_bound many
  | helper i =>
    have size : (i : ℚ) ≤ ((i.sqrt : ℚ) + 1) ^ 2 := by
      rw [sq]
      exact_mod_cast (Nat.lt_succ_sqrt i).le
    obtain ⟨P, prices, high⟩ := Ceiling.omit_helper many (by simp) size
    exact ⟨P, _, prices, high⟩

theorem minimal_iff (today : ∀ n, n ≤ h n) : Minimal h ↔ ¬ Limited h := by
  constructor
  · rintro ⟨f, m⟩
    exact (defeat_iff today).mp ⟨f, m.win⟩
  intro wide
  exact ⟨_, irreducible (long_iff.mpr wide) today⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
