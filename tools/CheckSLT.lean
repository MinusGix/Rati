/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Util.CollectAxioms
import Hironaka.Resolution.Standard.Analytic
import SLT
import RatiSLT
import RatiSLT.Analytic
import RatiSLTExamples.ProductCoin
import RatiSLTExamples.ProbeRates
import RatiSLTExamples.InductionProduct
import RatiSLTExamples.InductionCopies
import RatiSLTExamples.InductionAudit

/-!
# Axiom audit for core Singular Learning Theory bridges and examples
-/

open Lean in
private def checkSLTResults (results : Array Name) : Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in results do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError m!"{decl} depends on unexpected axioms {extra}"
    logInfo m!"{decl} uses {axioms}"

run_cmd checkSLTResults #[
    ``Rati.SLT.excessLoss_eq_klDiv_sub,
    ``Rati.SLT.hasLLCExponentsOn_iid_iff,
    ``Rati.SLT.exponents_le_of_blackwellDominates,
    ``Rati.SLT.gibbsCost_rate,
    ``Rati.SLT.temperedCost_rate,
    ``Rati.SLT.Disclosure.Volume.threshold,
    ``Rati.SLT.Disclosure.ae_safe,
    ``Rati.SLT.Disclosure.safe_iff_score,
    ``exists_proper_analytic_monomialization,
    ``SingularLearningTheory.exists_resolution_of_isConnected,
    ``SingularLearningTheory.free_energy_formula,
    ``SingularLearningTheory.free_energy_formula_expectation]
