/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Util.CollectAxioms
import Hironaka.Resolution.Standard.Analytic
import SLT
import RatiSLT.Analytic
import RatiSLT.ProbeRisk
import RatiSLTExamples.ProductCoin
import RatiSLTExamples.EmpiricalProbes
import RatiSLTExamples.WeakLimits
import RatiSLTExamples.Critical
import RatiSLTExamples.RetainedHistory
import RatiSLTExamples.PowerPriors
import RatiSLTExamples.PriorDecisions
import RatiSLT.ProbeMoments
import RatiSLTExamples.ExpectedCosts

/-! Check the combined imports and the transitive axioms of the main results. -/

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[
    ``Rati.Learning.ProbDist.integral_toPMF,
    ``Rati.Learning.ProbDist.pi_toMeasure,
    ``Rati.Learning.klDiv_pi,
    ``Rati.Learning.two_point_square_loss_rand,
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
    ``Rati.SLT.uniform_posteriorMean_bounds,
    ``Rati.SLT.posteriorMean_rate,
    ``Rati.SLT.HasRateInProbability.tendstoInMeasure_zero_iff,
    ``Rati.SLT.posteriorMean_exp_stability,
    ``Rati.SLT.DiscountProbe.kl_choice_taylor,
    ``Rati.SLT.DiscountProbe.likelihood_ratio,
    ``Rati.SLT.DiscountProbe.divergence_bounds,
    ``Rati.SLT.DiscountProbe.IsProbeSample.score_moment,
    ``Rati.SLT.DiscountProbe.designCost_bounds,
    ``Rati.SLT.DiscountProbe.designCost_rate,
    ``Rati.SLT.DiscountProbe.attenuated_policy,
    ``Rati.SLT.DiscountProbe.knownCost_rate,
    ``Rati.SLT.DiscountProbe.latentCost_rate,
    ``Rati.SLT.DiscountProbe.knownCost_consistent_iff,
    ``Rati.SLT.DiscountProbe.latentCost_consistent_iff,
    ``Rati.SLT.DiscountProbe.cumulative_diverges_iff,
    ``Rati.SLT.DiscountProbe.batch_consistency,
    ``Rati.SLT.DiscountProbe.cumulative_consistency,
    ``Rati.SLT.DiscountProbe.subcritical_rates,
    ``Rati.SLT.DiscountProbe.critical_cumulative_rates,
    ``Rati.SLT.DiscountProbe.uniform_prior_limit,
    ``Rati.SLT.DiscountProbe.supercritical_batch_limits,
    ``Rati.SLT.bounded_array_clt,
    ``Rati.SLT.charFun_error_bounded_sum,
    ``Rati.SLT.DiscountProbe.information_lower,
    ``Rati.SLT.DiscountProbe.divergence_quadratic_error,
    ``Rati.SLT.DiscountProbe.scaled_score_clt,
    ``Rati.SLT.DiscountProbe.score_clt_finite,
    ``Rati.SLT.DiscountProbe.score_clt_divergent,
    ``Rati.SLT.DiscountProbe.designCost_gaussian_error,
    ``Rati.SLT.DiscountProbe.designCost_gaussian_limit,
    ``Rati.SLT.DiscountProbe.gaussianCost_tendsto_one,
    ``Rati.SLT.DiscountProbe.critical_batch_limits,
    ``Rati.SLT.DiscountProbe.critical_batch_no_constant,
    ``Rati.SLT.ae_tendsto_sum_of_summable_variance,
    ``Rati.SLT.normalized_sum_tendsto_zero,
    ``Rati.SLT.ae_normalized_sum_tendsto_zero,
    ``Rati.SLT.DiscountProbe.IsProbeSample.ae_score_div_strength,
    ``Rati.SLT.DiscountProbe.historyCost_prior_comparison,
    ``Rati.SLT.DiscountProbe.IsProbeSample.ae_history_limit,
    ``Rati.SLT.DiscountProbe.designCost_recovers_signal,
    ``Rati.SLT.DiscountProbe.IsProbeSample.ae_signal_recovery,
    ``Rati.SLT.ProbeRates.coordinate_cost_le,
    ``Rati.SLT.ProbeRates.coordinate_cost_tendsto_zero,
    ``Rati.SLT.DiscountProbe.ae_finite_history,
    ``Rati.SLT.DiscountProbe.cumulative_ae_iff,
    ``Rati.SLT.DiscountProbe.cumulative_decay_ae_iff,
    ``Rati.SLT.DiscountProbe.probeChannel_kl,
    ``Rati.SLT.DiscountProbe.minimax_lower,
    ``Rati.SLT.DiscountProbe.randomized_pair_lower,
    ``Rati.SLT.DiscountProbe.estimate_risk_upper,
    ``Rati.SLT.DiscountProbe.consistent_estimator_iff,
    ``Rati.SLT.DiscountProbe.latent_minimax,
    ``Rati.SLT.DiscountProbe.power_exponents,
    ``Rati.SLT.DiscountProbe.powerPrior_same_evidence,
    ``Rati.SLT.DiscountProbe.powerMoment_rate,
    ``Rati.SLT.DiscountProbe.powerScale_eq,
    ``Rati.SLT.DiscountProbe.powerCost_rate,
    ``Rati.SLT.DiscountProbe.powerCost_consistent_iff,
    ``Rati.SLT.DiscountProbe.hasDerivAt_likelihood,
    ``Rati.SLT.DiscountProbe.score_decrease,
    ``Rati.SLT.DiscountProbe.productMean_identity,
    ``Rati.SLT.DiscountProbe.productMean_same_predictions,
    ``Rati.SLT.DiscountProbe.productMean_error,
    ``Rati.SLT.DiscountProbe.powerCost_two,
    ``Rati.SLT.DiscountProbe.powerCost_two_floor,
    ``Rati.SLT.DiscountProbe.powerCost_limit,
    ``Rati.SLT.DiscountProbe.powerCost_decisions,
    ``Rati.SLT.sublevel_outer_shell,
    ``Rati.SLT.weightedPrior_loss_power,
    ``Rati.SLT.uniform_posterior_envelope,
    ``Rati.SLT.uniform_posterior_loss,
    ``Rati.SLT.uniform_posterior_exp_loss,
    ``Rati.SLT.DiscountProbe.IsProbeSample.joint_law,
    ``Rati.SLT.DiscountProbe.signal_cost_bound,
    ``Rati.SLT.DiscountProbe.meanCost_lower,
    ``Rati.SLT.DiscountProbe.signal_power_rate,
    ``Rati.SLT.DiscountProbe.mean_signal_bounds,
    ``Rati.SLT.gaussian_mixture,
    ``Rati.SLT.exp_square_le,
    ``Rati.SLT.DiscountProbe.score_mgf,
    ``Rati.SLT.DiscountProbe.score_exp_square,
    ``Rati.SLT.DiscountProbe.meanCost_envelope,
    ``Rati.SLT.DiscountProbe.mean_signal_tail,
    ``Rati.SLT.DiscountProbe.mean_signal_power_bounds,
    ``Rati.SLT.DiscountProbe.known_mean_bounds,
    ``Rati.SLT.DiscountProbe.product_mean_bounds,
    ``Rati.SLT.DiscountProbe.latent_mean_bounds,
    ``Rati.SLT.DiscountProbe.expected_costs,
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
