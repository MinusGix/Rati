/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandGuard

/-!
# The exact criterion for a fixed menu

The following tests have identical strength. For each single
funded expression sequence, supply its own market on the menu.
Or for each countable list of adaptive policies, supply one
shared market with every price on the menu and in the unit interval.

For necessity, even the diagonal alone suffices. A single static
sequence of expressions has a uniform deadline for every target.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Band

open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal)
open OpenFrontier Universal.Effective
open Adaptive (Policy)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)
variable {D : Prices} {A : Set ℚ} {P : Path} {u : Bits}
  {k i n : ℕ} {c : ℚ}
open Universal (FiniteCost)
variable {M : ℕ → Set ℚ} {a : ℕ → ℚ} {l r : ℚ}

theorem stationary :
    Moving.Windows (test (fun _ => A)) ↔ NearOne A := by
  rw [windows_iff]
  constructor
  · rintro ⟨c, pos, le, a, cost, dense⟩
    refine ⟨c, pos, le, fun l r lo gap hi => ?_⟩
    obtain ⟨n, _, small⟩ := cost.small 0 (half_pos lo)
    exact dense n l r ((small n le_rfl).trans_lt (half_lt_self lo)) gap hi
  rintro ⟨c, pos, le, dense⟩
  exact ⟨c, pos, le, fun _ => 0, ⟨fun _ => le_rfl, 0, fun _ => by simp⟩, fun _ => dense⟩

theorem missing (lack : ¬ NearOne A) :
    ∃ C : Code, Profile.Funded C.toTrader ∧ ∀ B, ∃ N, ∀ P : Path, (∀ n, P n n ∈ A) →
      ∃ n < N, ∃ w ∈ bits.atDay n, B < worldProfit P bitPayoff (C.toTrader P) w n := by
  obtain ⟨_, _, fund, force⟩ := Counter.diagonal (mt stationary.mp lack)
  exact ⟨_, fund, force⟩

theorem individual_iff :
    (∀ C : Code, Profile.Funded C.toTrader → ∃ P : Path, (∀ n, P n n ∈ A) ∧
      ¬ ExploitsStream bits bitPayoff P (C.toTrader P)) ↔ NearOne A := by
  constructor
  · intro can
    by_contra lack
    obtain ⟨C, fund, hit⟩ := missing lack
    obtain ⟨P, ok, safe⟩ := can C fund
    apply safe
    refine ⟨⟨1, fund P⟩, fun B => ?_⟩
    obtain ⟨_, due⟩ := hit B
    obtain ⟨n, _, peak⟩ := due P ok
    exact ⟨n, peak⟩
  intro room C _
  obtain ⟨P, fit, _, safe⟩ := adaptive room fun _ => Policy.ofStrategy C
  exact ⟨P, fun n => fit n n, protects_iff.mp safe 0⟩

theorem adaptive_iff :
    (∀ e : ℕ → Policy ℕ, ∃ P, Admits (constant A) P ∧
      (∀ n j, 0 ≤ P n j ∧ P n j ≤ 1) ∧
      Protects bits bitPayoff (fun i => (e i).toTrader) P) ↔ NearOne A := by
  refine ⟨fun can => individual_iff.mp fun C _ => ?_, adaptive⟩
  obtain ⟨P, fit, _, safe⟩ := can fun _ => Policy.ofStrategy C
  exact ⟨P, fun n => fit n n, protects_iff.mp safe 0⟩

end Band

end Rati.LogicalInduction.Compact
