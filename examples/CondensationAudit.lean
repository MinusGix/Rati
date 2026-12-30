/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Rati.Bridge.LearnedMemory
import Rati.Learning
import examples.Condensation

/-!
# Check the logical dependencies of the condensation results

Inspect all declarations from the imported condensation and learning modules,
the bridge to decision memory, and the worked examples.
Any additional axiom outside `propext`, `Classical.choice`, and `Quot.sound` fails the build.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`Rati.Condensation).isPrefixOf name || (`Rati.Learning).isPrefixOf name ||
        name == `Rati.Bridge.LearnedMemory || name == `examples.Condensation do continue
    modules := modules + 1
    for info in data.constants do
      if info.isTheorem then thms := thms + 1
      count := count + 1
      for ax in ← collectAxioms info.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {info.name} from {name}"
  logInfo m!"Checked {count} declarations including {thms} theorems in {modules} modules"
