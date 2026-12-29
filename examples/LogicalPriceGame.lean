/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSlowSeparation

/-!
# A one-claim market that must depend on the trader family

The game survives with a fixed positive stake, but every path
admits an exploiting schedule. Each block quadruples in length as
the uncertainty halves. All the allowed prices are interior.
-/

namespace LogicalPriceGameExamples

open Rati.LogicalInduction

open Compact Compact.Slow

#guard (List.map (fun n => (block n, tick n)) [0, 1, 255, 256, 1279, 1280]) ==
  [(0, 0), (0, 1), (0, 255), (1, 0), (1, 1023), (2, 0)]

#guard (List.map (fun b => (radius b, mesh b)) [0, 1, 2]) ==
  [(1, 1/256), (1/2, 1/1024), (1/4, 1/4096)]

#guard (List.map (fun b => ((span b : ℚ) - 1) * mesh b / 2) [0, 1, 2]) ==
  [255/512, 1023/2048, 4095/8192]

example : Universal.UniformlyResolves worlds payoff ∧ ¬ Universal.Contracts worlds payoff :=
  ⟨resolves, no_contraction⟩

example : ∀ k, ¬ Game.Within worlds payoff menus k 0 (1 / 8, 0) := horizons

example : IsLogicalInductorStream worlds payoff Set.univ 0 ∧
    ¬ Panel.UniversalMarket worlds payoff menus := ⟨reference, no_universal⟩

example (C V : Type*) : Game.Selects C V worlds payoff menus := selects C V

example : Panel.Joint worlds payoff menus ∧ ¬ Panel.FutureBudget worlds payoff menus :=
  ⟨causal.joint, no_budget⟩

end LogicalPriceGameExamples
