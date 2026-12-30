/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Util.CollectAxioms
import Hironaka.Resolution.Standard.Analytic
import SLT
import RatiSLT
import RatiSLT.Analytic
import RatiSLT.Analytic.Risk
import RatiSLT.Analytic.WBIC
import RatiSLT.Analytic.Recurrence
import RatiSLT.Analytic.VertexMarket
import RatiSLTExamples
import RatiSLTExamples.PhaseTransition
import RatiSLTExamples.ValueLearning
import RatiSLTExamples.EmpiricalMarket

/-!
# Axiom audit for core Singular Learning Theory bridges and examples
-/

open Lean in
private def checkSLTResults (results : Array Name) (verbose := true) :
    Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in results do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError m!"{decl} depends on unexpected axioms {extra}"
    if verbose then logInfo m!"{decl} uses {axioms}"

run_cmd checkSLTResults #[
    ``Rati.SLT.excessLoss_eq_klDiv_sub,
    ``Rati.SLT.hasLLCExponentsOn_iid_iff,
    ``Rati.SLT.exponents_le_of_blackwellDominates,
    ``Rati.SLT.ideal_eq_of_blackwellEquiv,
    ``Rati.SLT.blackwell_refinement,
    ``Rati.SLT.Sublevel.strict_iff_moments,
    ``Rati.SLT.Sublevel.separation_iff,
    ``Rati.SLT.Sublevel.threshold,
    ``Rati.SLT.Sublevel.finite_bounds,
    ``Rati.SLT.Sublevel.moment_iff,
    ``Rati.SLT.Sublevel.Region.mem_iff_moment,
    ``Rati.SLT.Sublevel.Region.filtration,
    ``Rati.SLT.Sublevel.Region.power_iff,
    ``Rati.SLT.Sublevel.Region.jump,
    ``Rati.SLT.Sublevel.Data.soft_iff,
    ``Rati.SLT.Sublevel.summable_ratio_iff,
    ``Rati.SLT.Sublevel.curve_market,
    ``Rati.SLT.Sublevel.Region.inductor_iff,
    ``Rati.SLT.Phase.Basin.adaptive_boundary,
    ``Rati.SLT.Phase.Basin.annealed_ideals,
    ``Rati.SLT.Phase.Basin.pooled_boundary,
    ``Rati.SLT.Phase.Basin.pooled_ideals_ae,
    ``Rati.SLT.gibbsCost_rate,
    ``Rati.SLT.temperedCost_rate,
    ``Rati.SLT.Phase.restricted_posterior,
    ``Rati.SLT.Phase.Localization.posterior_formula,
    ``Rati.SLT.Phase.Localization.temperedCost_rate_iff,
    ``Rati.SLT.Phase.Paired.exists_rate_iff,
    ``Rati.SLT.Phase.Basin.paired,
    ``Rati.SLT.Phase.Basin.pooledCost_rate_iff,
    ``Rati.SLT.Phase.Basin.exists_pooledCost_rate_iff,
    ``Rati.SLT.Phase.Basin.pooledCost_zero_iff,
    ``Rati.SLT.Signal.Model.risk_powerLog,
    ``Rati.SLT.Phase.Basin.joint,
    ``Rati.SLT.Phase.Basin.Joint.total_limit,
    ``Rati.SLT.Phase.Basin.Joint.group_limit,
    ``Rati.SLT.Phase.Basin.Joint.group_win_limit,
    ``Rati.SLT.Phase.Basin.Joint.confidence_limit,
    ``Rati.SLT.Phase.Basin.Joint.win_limit,
    ``Rati.SLT.Phase.Basin.Joint.supportLaw,
    ``Rati.SLT.Phase.Gaussian.zero_orthant_iff,
    ``Rati.SLT.Phase.Basin.Joint.chance_pos_iff,
    ``Rati.SLT.Phase.Basin.vanishes_iff,
    ``Rati.SLT.Phase.Basin.learnablePart_vertices,
    ``Rati.SLT.Phase.Basin.uniform_posterior,
    ``Rati.SLT.Phase.Basin.empirical_selection_iff,
    ``Rati.SLT.Phase.Basin.selection_iff,
    ``Rati.SLT.Phase.Basin.phaseLaw_iff,
    ``Rati.SLT.Phase.Basin.waic_limit,
    ``Rati.Values.Decision.value_lt_iff,
    ``Rati.Values.Decision.common_policy_iff,
    ``Rati.Values.Decision.gain_sq_le_centered,
    ``Rati.Values.Decision.gain_sq_sharp,
    ``Rati.Values.Decision.energy_as_gain,
    ``Rati.Values.Decision.obstruction_iff,
    ``Rati.SLT.Phase.Experiment.solvable_iff,
    ``Rati.SLT.Phase.Experiment.barrier,
    ``Rati.SLT.Phase.shared_choice_iff,
    ``Rati.SLT.Phase.Competition.decision_iff,
    ``Rati.SLT.Phase.LossFamily.positive_gain_iff,
    ``Rati.SLT.Phase.LossFamily.question_energy,
    ``Rati.SLT.Phase.LossFamily.question_values,
    ``Rati.SLT.Phase.LossFamily.individual_not_shared,
    ``Rati.SLT.Phase.report_separation_iff,
    ``Rati.SLT.Phase.LossFamily.partition_window,
    ``Rati.SLT.Phase.LossFamily.sample_size_jump,
    ``Rati.SLT.Phase.ProfileBounds.expect_zero_iff,
    ``Rati.SLT.Phase.ProfileBounds.risk_zero_iff,
    ``Rati.SLT.Phase.ProfileBounds.floor_of_not_zero,
    ``Rati.SLT.Phase.SampleSize.stages_iff,
    ``Rati.SLT.Phase.SampleSize.design,
    ``Rati.SLT.Phase.SampleSize.edge,
    ``Rati.SLT.Signal.Family.root_correction,
    ``Rati.SLT.Signal.Family.common_part,
    ``Rati.SLT.NormalCrossing.Monomial.volume_exponents,
    ``Rati.SLT.NormalCrossing.Monomial.fiberBox_full_iff,
    ``Rati.SLT.NormalCrossing.Monomial.sign_error_half,
    ``Rati.SLT.NormalCrossing.Monomial.moment_zero_iff,
    ``Rati.SLT.NormalCrossing.Monomial.variance_rates,
    ``Rati.SLT.NormalCrossing.Monomial.sign_vs_magnitude,
    ``Rati.SLT.NormalCrossing.Conflict.no_common_rate,
    ``Rati.SLT.NormalCrossing.Harm.rare_harm_iff,
    ``Rati.SLT.NormalCrossing.Harm.risk_regions,
    ``Rati.SLT.NormalCrossing.Series.trajectory,
    ``Rati.SLT.NormalCrossing.Series.regret,
    ``Rati.SLT.NormalCrossing.Series.risk_at_crossing,
    ``Rati.SLT.NormalCrossing.Series.spikes,
    ``Rati.SLT.NormalCrossing.Shape.stochastic,
    ``Rati.SLT.NormalCrossing.Shape.free_energy_formula,
    ``Rati.SLT.NormalCrossing.Shape.moment_rate,
    ``Rati.SLT.NormalCrossing.sample_size_switch,
    ``Rati.SLT.NormalCrossing.sample_size_bracket,
    ``Rati.SLT.NormalCrossing.partition_bracket,
    ``Rati.SLT.NormalCrossing.decision_bracket,
    ``Rati.SLT.NormalCrossing.decision_gain_iff,
    ``Rati.SLT.NormalCrossing.robust_choice_iff,
    ``Rati.SLT.NormalCrossing.logistic_transition,
    ``Rati.SLT.NormalCrossing.mean_vs_sample,
    ``Rati.SLT.NormalCrossing.midpoint_vanishes,
    ``Rati.SLT.NormalCrossing.learnablePart_jump,
    ``Rati.SLT.summable_prob_le,
    ``Rati.SLT.HasRateInProbability.ae_diverges,
    ``Rati.SLT.Phase.Stream.zero_one,
    ``Rati.SLT.Phase.Stream.failure_of_upper_rate,
    ``Rati.SLT.Phase.Paired.iid_buy,
    ``Rati.SLT.Phase.PartialSums.maximal_sq,
    ``Rati.SLT.Phase.PartialSums.ae_sublog,
    ``Rati.SLT.Phase.Noise.moment,
    ``Rati.SLT.Phase.Noise.ae_summable,
    ``Rati.SLT.Phase.Frequencies.simultaneous,
    ``Rati.SLT.Phase.Basin.residual_control,
    ``Rati.SLT.Phase.Expansion.market,
    ``Rati.SLT.Phase.Expansion.ratio_boundary,
    ``Rati.SLT.Phase.maxSquare_anytime,
    ``Rati.SLT.Phase.Basin.anytime_posterior,
    ``Rati.SLT.Phase.Basin.residual_log,
    ``Rati.SLT.Phase.Basin.deviation_tight,
    ``Rati.SLT.Phase.Basin.Tempering.relative_limit,
    ``Rati.SLT.Phase.Basin.tempered_free_energy,
    ``Rati.SLT.Phase.Basin.tempered_posterior,
    ``Rati.SLT.Phase.Basin.logCenter_odds,
    ``Rati.SLT.Phase.Basin.Valid.wbic_integral,
    ``Rati.SLT.Phase.Basin.Valid.unique_iff,
    ``Rati.SLT.Phase.Basin.Tempering.training_limit,
    ``Rati.SLT.Phase.Basin.Tempering.generalization_limit,
    ``Rati.SLT.Phase.Basin.wbic_iff,
    ``Rati.SLT.Phase.Basin.wbic_consistent,
    ``Rati.SLT.Phase.Basin.optimal_consistent,
    ``Rati.SLT.Phase.Basin.estimator_consistent,
    ``Rati.SLT.Phase.Basin.wbic_strong,
    ``Rati.SLT.Phase.Basin.recovery_consistent,
    ``Rati.SLT.Phase.Basin.recovery_strong,
    ``Rati.SLT.Phase.Basin.predict_posterior,
    ``Rati.SLT.Phase.Basin.Tempering.energy_scale,
    ``Rati.SLT.Phase.Stream.recurrent,
    ``Rati.SLT.Phase.Walk.crossings,
    ``Rati.SLT.Phase.Walk.Crossings.passage,
    ``Rati.SLT.Phase.Line.Repeated.supports,
    ``Rati.SLT.Phase.Line.Repeated.wins_iff,
    ``Rati.SLT.Phase.Line.Repeated.itinerary,
    ``Rati.SLT.Phase.Line.Sharp.limits_iff,
    ``Rati.SLT.Phase.Line.mixture_iff_adjacent,
    ``Rati.SLT.Phase.Line.ClusterLaw.itinerary,
    ``Rati.SLT.Phase.Basin.OnLine.repeated,
    ``Rati.SLT.Phase.Basin.OnLine.spikes,
    ``Rati.SLT.Phase.Basin.OnLine.sharp,
    ``Rati.SLT.Phase.Basin.OnLine.clusters,
    ``Rati.SLT.Phase.Basin.OnLine.invLog_clusters,
    ``Rati.SLT.Phase.Basin.OnLine.stable_supports,
    ``Rati.SLT.Phase.Basin.OnLine.reversals,
    ``Rati.SLT.Phase.Basin.binary,
    ``Rati.SLT.NormalCrossing.Excursion.itinerary,
    ``Rati.SLT.NormalCrossing.Excursion.hidden_market,
    ``Rati.SLT.NormalCrossing.Excursion.curve,
    ``Rati.SLT.NormalCrossing.Excursion.adaptive,
    ``Rati.SLT.Phase.Basin.energy_ae_div,
    ``Rati.SLT.Phase.Basin.pooledCost_settled,
    ``Rati.SLT.Phase.Basin.pooledCost_exploited,
    ``Rati.SLT.Phase.Basin.pooledCost_boundary,
    ``Rati.SLT.Signal.Model.riskShare_iff,
    ``Rati.SLT.Signal.Model.risk_boundary,
    ``Rati.SLT.Signal.Model.market,
    ``Rati.SLT.Disclosure.criterion_iff,
    ``Rati.SLT.NormalCrossing.Conflict.mixed_market,
    ``Rati.SLT.NormalCrossing.DisclosurePhases.switches,
    ``Rati.SLT.NormalCrossing.DisclosurePhases.risk_regions,
    ``Rati.SLT.NormalCrossing.DisclosurePhases.market,
    ``Rati.SLT.NormalCrossing.DisclosurePhases.adapted,
    ``Rati.SLT.NormalCrossing.DisclosurePhases.criterion,
    ``Rati.SLT.Sublevel.weight_order,
    ``Rati.SLT.Sublevel.weighted_ratio_iff,
    ``Rati.SLT.Phase.Basin.pooled_test,
    ``Rati.SLT.Phase.Basin.ae_share,
    ``Rati.SLT.Disclosure.Dated.PromptBook.limited_iff,
    ``Rati.SLT.Disclosure.Dated.PromptBook.all_iff,
    ``Rati.SLT.Disclosure.Dated.buyers_iff,
    ``Rati.SLT.Disclosure.Dated.sellers_iff,
    ``Rati.SLT.Disclosure.Dated.sides_iff,
    ``Rati.SLT.Disclosure.Dated.all_iff,
    ``Rati.SLT.Disclosure.Dated.book_iff,
    ``Rati.SLT.Disclosure.Dated.sharp_iff,
    ``Rati.SLT.Disclosure.Dated.some_delay_iff,
    ``Rati.SLT.Disclosure.Dated.Schedule.curve_iff,
    ``Rati.SLT.Disclosure.Dated.Schedule.pooled_iff,
    ``Rati.SLT.Disclosure.Dated.Schedule.ideal_iff,
    ``Rati.SLT.Disclosure.Dated.Schedule.wider,
    ``Rati.SLT.Disclosure.Dated.Schedule.share_iff,
    ``Rati.SLT.Disclosure.Dated.Schedule.report_iff,
    ``Rati.SLT.Disclosure.Dated.recurrent,
    ``Rati.SLT.Disclosure.Dated.schedule_iff,
    ``Rati.SLT.NormalCrossing.Excursion.review_boundaries,
    ``Rati.SLT.Phase.peak_noise,
    ``Rati.SLT.Sublevel.block_comparison,
    ``Rati.SLT.Sublevel.Data.preserves_ae,
    ``Rati.SLT.Disclosure.Dated.Schedule.covered_iff,
    ``Rati.SLT.Phase.Basin.critical_fit,
    ``Rati.SLT.Phase.Basin.critical_cover,
    ``Rati.SLT.Phase.Basin.review_ae,
    ``Rati.SLT.Phase.Basin.report_review_ae,
    ``Rati.SLT.Phase.Basin.daily_ae,
    ``Rati.SLT.Phase.Stream.FrequentBlocks.infinite,
    ``Rati.SLT.Phase.Basin.Joint.vertex_iff_blocks,
    ``Rati.SLT.Phase.Basin.OnLine.vertex_iff_extreme,
    ``Rati.SLT.Phase.Basin.vertex_review_ae,
    ``Rati.SLT.Phase.Basin.vertex_daily_ae,
    ``Rati.SLT.Phase.Basin.vertex_report_ae,
    ``Rati.SLT.Phase.Basin.vertex_itinerary,
    ``Rati.SLT.Phase.Basin.vertex_no_delay,
    ``Rati.SLT.Phase.Basin.vertex_delay_iff,
    ``Rati.SLT.NormalCrossing.Excursion.review_transition,
    ``Rati.SLT.Disclosure.Volume.threshold,
    ``Rati.SLT.Disclosure.ae_safe,
    ``Rati.SLT.Disclosure.safe_iff_score,
    ``exists_proper_analytic_monomialization,
    ``SingularLearningTheory.exists_resolution_of_isConnected,
    ``SingularLearningTheory.free_energy_formula,
    ``SingularLearningTheory.free_energy_formula_expectation]

/- Check the full integration too, including helpers and model definitions.
The named checks above also ensure that the optional targets stay imported. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut thms : Nat := 0
  let mut results : Array Name := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`RatiSLT).isPrefixOf name || (`RatiSLTExamples).isPrefixOf name ||
        name == `Rati.Values.DecisionSplitting do continue
    modules := modules + 1
    for info in data.constants do
      if info.isTheorem then thms := thms + 1
      results := results.push info.name
  checkSLTResults results false
  logInfo m!"Checked {results.size} declarations including {thms} theorems in {modules} modules"
