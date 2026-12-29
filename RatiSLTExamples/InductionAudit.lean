/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import RatiSLT.InductionBlocks
import RatiSLT.InductionConcept
import RatiSLT.InductionEvidence
import RatiSLT.InductionGibbs
import RatiSLT.InductionLogWealth
import RatiSLT.InductionMarket
import RatiSLT.InductionOptimum
import RatiSLT.InductionPosterior
import RatiSLT.InductionQuery
import RatiSLT.InductionRegion
import RatiSLT.InductionReuse
import RatiSLT.InductionScore
import RatiSLT.InductionSearch
import RatiSLT.InductionSeries
import RatiSLT.InductionSettlement
import RatiSLT.InductionThreshold
import RatiSLT.InductionTypical
import RatiSLTExamples.InductionProduct

/-! Check all imported declarations in the logical induction and SLT bridge. -/

open Lean Elab Command in
run_cmd do
  let targets := #[
    `RatiSLT.InductionBlocks,
    `RatiSLT.InductionConcept,
    `RatiSLT.InductionEvidence,
    `RatiSLT.InductionGibbs,
    `RatiSLT.InductionLogWealth,
    `RatiSLT.InductionMarket,
    `RatiSLT.InductionOptimum,
    `RatiSLT.InductionPosterior,
    `RatiSLT.InductionQuery,
    `RatiSLT.InductionRegion,
    `RatiSLT.InductionReuse,
    `RatiSLT.InductionScore,
    `RatiSLT.InductionSearch,
    `RatiSLT.InductionSeries,
    `RatiSLT.InductionSettlement,
    `RatiSLT.InductionThreshold,
    `RatiSLT.InductionTypical,
    `RatiSLTExamples.InductionProduct]
  let env ← getEnv
  let mut modules : Nat := 0
  let mut thms : Nat := 0
  let mut count : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless targets.contains name do continue
    modules := modules + 1
    for info in data.constants do
      if info.isTheorem then thms := thms + 1
      count := count + 1
      for ax in ← collectAxioms info.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {info.name} from {name}"
  unless modules == targets.size do
    throwError "Missing imports. Found {modules} of {targets.size} audit targets"
  logInfo m!"Checked {count} declarations including {thms} theorems in {modules} modules"
