/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Util.CollectAxioms
import Hironaka.Resolution.Standard.Analytic
import SLT
import RatiSLTExamples.ProductCoin

/-! Check the combined imports and the transitive axioms of the main results. -/

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[
    ``Rati.Learning.ProbDist.integral_toPMF,
    ``Rati.SLT.excessLoss_eq_klDiv_sub,
    ``Rati.SLT.excessLoss_eq_zero_iff,
    ``Rati.SLT.excessLoss_iid,
    ``Rati.SLT.hasLLCExponentsOn_iid_iff,
    ``Rati.SLT.experimentLoss_le_of_blackwellDominates,
    ``Rati.SLT.exponents_le_of_blackwellDominates,
    ``Rati.SLT.hasLLCExponentsOn_iff_of_blackwellEquiv,
    ``Rati.SLT.ProductCoin.batch_exponents,
    ``Rati.SLT.hasLLCExponentsOn_iff_of_sufficient,
    ``exists_proper_analytic_monomialization,
    ``SingularLearningTheory.exists_resolution_of_isConnected,
    ``SingularLearningTheory.free_energy_formula,
    ``SingularLearningTheory.free_energy_formula_expectation]
  for decl in results do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError m!"{decl} depends on unexpected axioms {extra}"
    logInfo m!"{decl} uses {axioms}"
