/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Util.CollectAxioms
import Hironaka.Resolution.Standard.Analytic
import SLT
import RatiSLT.Analytic
import RatiSLTExamples.ProductCoin
import RatiSLTExamples.EmpiricalProbes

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
    ``Rati.SLT.laplaceRatio_rate,
    ``Rati.SLT.gibbsCost_rate,
    ``Rati.SLT.empiricalCost_rate,
    ``Rati.SLT.HasRateInProbability.below_threshold,
    ``Rati.SLT.relativeFluctuations_of_features,
    ``Rati.SLT.relativeFluctuations_finite,
    ``Rati.SLT.samplePosteriorCost_eq_gibbsCost,
    ``Rati.SLT.samplePosteriorCost_rate,
    ``Rati.SLT.excessLoss_prod,
    ``Rati.SLT.relativelyFiniteVariance_prod,
    ``Rati.SLT.temperedCost_rate,
    ``Rati.SLT.exists_temperedCost_rate,
    ``Rati.SLT.ProbeRates.base_rate,
    ``Rati.SLT.ProbeRates.direct_rate,
    ``Rati.SLT.ProbeRates.calibration_rate,
    ``Rati.SLT.ProbeRates.equal_evidence,
    ``Rati.SLT.ProbeRates.different_decisions,
    ``Rati.SLT.DiscountProbe.fixedPointPolicy_eq_choice,
    ``Rati.SLT.DiscountProbe.matched,
    ``Rati.SLT.DiscountProbe.rfv_choice,
    ``Rati.SLT.DiscountProbe.unknown_empirical_rate,
    ``Rati.SLT.DiscountProbe.known_empirical_rate,
    ``Rati.SLT.DiscountProbe.paired_dominates,
    ``Rati.SLT.DiscountProbe.paired_equal_evidence,
    ``Rati.SLT.DiscountProbe.direct_empirical_rate,
    ``Rati.SLT.DiscountProbe.calibration_empirical_rate,
    ``Rati.SLT.DiscountProbe.different_empirical_decisions,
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
