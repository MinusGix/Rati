/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSlowBarrier
import Rati.LogicalInduction.CompactSlowVariation
import Rati.LogicalInduction.CompactGameCredit

/-!
# Protection after seeing the traders is strictly weaker

One bounded, uniformly resolving claim suffices. Every price
menu is finite and uniformly interior. The origin is a universally
safe unrestricted price. The game can defend one eighth from day
zero, but no path through these menus is universally safe.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slow

open BooleanFrontier
open Universal

variable {n b t : ℕ} {p : Unit → ℚ} {a : Gamble Unit ℚ}

theorem stake : ¬ Game.Wins worlds payoff menus 0 (1 / 8, 0) :=
  Game.stake certificate interior (by norm_num)

theorem horizons (k) : ¬ Game.Within worlds payoff menus k 0 (1 / 8, 0) :=
  fun win => stake win.wins

theorem selects (C V : Type*) : Game.Selects C V worlds payoff menus :=
  fun _ => certificate.choose interior

theorem causal : Game.Causal worlds payoff menus := (selects ℕ Bool).causal

theorem filled (n) : (menus n).Nonempty := causal.joint.individual.filled n

theorem viable : Game.Viable worlds payoff menus :=
  ⟨filled, fun i => (origin i).finiteUpside, 0, 1 / 8, by norm_num, stake⟩

theorem no_budget : ¬ Panel.FutureBudget worlds payoff menus := by
  intro pass
  exact no_universal (Panel.Priceable.universal resolves (Filter.Eventually.of_forall closed)
    ⟨filled, fun i => (origin i).finiteUpside, fun _ => ⟨persists_of_safe reference, pass⟩⟩)

theorem no_contraction : ¬ Contracts worlds payoff := by
  intro contracts
  have ok := (Game.priceable_iff (Filter.Eventually.of_forall closed) contracts).mp viable
  exact no_budget (ok.2.2 interior.live).2

theorem separation (C V : Type*) :
    UniformlyResolves worlds payoff ∧ (∀ i, (menus i).Finite) ∧
    Game.Selects C V worlds payoff menus ∧ ¬ Panel.UniversalMarket worlds payoff menus :=
  ⟨resolves, finite, selects C V, no_universal⟩

end Slow

end Rati.LogicalInduction.Compact
