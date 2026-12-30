# Singular Learning Theory (`slt`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `active` · **Core:** 63 files (19,239 L, avg 305 L/file) · **Sprawl:** 11 files (cap 11)

**Summary:** Comparator-verified Watanabe and Hironaka foundations in vendor/slt and vendor/hironaka. RatiSLT proves empirical competition between arbitrary finite families of singular basins, Gaussian fluctuations at incompatible loss ties, posterior risk across multiple singularities, sample-size and temperature thresholds, posterior concept formation, WBIC and joint estimation from three temperatures, value and bias confounding, KL and Blackwell results, and deterministic and empirical disclosure markets.

**Main gaps:** Non-asymptotic singular complexity in Logical Induction and InfraLI (Track B), empirical belief and value-basin switches there, Gaussian fluctuations of WBIC, and the remaining DiscountProbe dependencies in Induction*.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Singular Learning Theory"]
    A0["● solid: Vendored Watanabe [Wat09] & VolumeScaling foundations"]
    P --> A0
    A1["● solid: Blackwell, batching and posterior disclosure markets"]
    P --> A1
    A2["● solid: Competing singularities and empirical posterior phases"]
    P --> A2
    A3["◌ unexplored: Non-asymptotic / structural SLT (multiplier ideals & tropicalization)"]
    P --> A3
    B0["Logical Induction, Online Calibration & Infra-RL (partial)"]
    P --> B0
    B1["Condensation & Shared Concepts (partial)"]
    P --> B1
    B2["Human Values, Representation & Alignment (partial)"]
    P --> B2
    B3["ml-models (none)"]
    P -.-> B3
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Non-asymptotic / structural SLT (multiplier ideals & tropicalization)** (`structural-nonasymptotic`) | `◌ unexplored` | **P1** | Nothing formalized yet (sketched in docs/VISION.md). | Core Track B target: formulate RLCT / jumping numbers via multiplier ideals, sublevel filtrations U_eps = {K < eps} as pro-objects / sublocales, and tropicalization of Bayesian inference as beta -> infinity — connecting singular geometry directly to Logical Induction & Infra-Bayesianism without n -> infinity asymptotics. |
| **Blackwell, batching and posterior disclosure markets** (`gibbs-li-bridge`) | `● solid` | **P1** | KL excess loss, batching invariance, Blackwell RLCT monotonicity, population capital and query duality, empirical risk and almost sure exploitation tests even when different references predict incompatible rates. | Extend the sharp summability converse to non-exposed references and broader critical temperatures. Integrate posterior odds into UniversalPrior or InfraLI. |
| **Competing singularities and empirical posterior phases** (`phase-transitions`) | `● solid` | **P1** | Track A gives exact loss and empirical odds thresholds, a two-term sample-size bracket, a random inverse-temperature crossing with logistic profile, a Gaussian vertex criterion for posterior survival, and shared observables that change with sample size at fixed loss gap or with inverse temperature at a critical loss schedule. One count event gives anytime posterior bounds with model-dependent constants. Three temperatures recover the competition throughout a diverging window of effective sample sizes. | Extend sharp limits to growing families, compute explicit Laplace constants for finite-sample error bounds and classify recurrent visits to basins of vanishing probability. |
| **Vendored Watanabe [Wat09] & VolumeScaling foundations** (`watanabe-foundations`) | `● solid` | **P2** | 43/43 comparator theorems in vendor/slt. RatiSLTExamples discharges the full empirical formula, posterior cost rates and expected WAIC calibration on analytic normal crossings with arbitrary powers, dimensions and prior orders. Analytic/Tempering and Analytic/WBIC give adaptive vanishing-temperature asymptotics, the leading WBIC and optimal temperature terms, the two-temperature RLCT estimator and recovery of multiplicity and amplitude. | Gaussian correction and parity in Watanabe 2013 Theorem 4. Joint order-one residual laws for distinct basins at fixed positive temperature. |

## 3. Cross-Pillar Bridges

- **↔ [`logical-induction`](logical-induction.md)** (`P1` · `partial`) — Anchors: [InductionEvidence.lean](../../../RatiSLT/InductionEvidence.lean), [InductionThreshold.lean](../../../RatiSLT/InductionThreshold.lean), [Settlement.lean](../../../RatiSLT/Phase/Settlement.lean), [Exchangeability.lean](../../../RatiSLT/Phase/Exchangeability.lean), [Pathwise.lean](../../../RatiSLT/Phase/Pathwise.lean), [Risk.lean](../../../RatiSLT/Analytic/Risk.lean), [EmpiricalMarket.lean](../../../RatiSLTExamples/EmpiricalMarket.lean)
  - *Question:* How do singular learning geometry (RLCT, Watanabe free energy, phase transitions, multiplier ideals / tropicalization) reshape Logical Induction, universal priors, and belief formation?
  - *Next:* Empirical free energies now drive an almost sure disclosure criterion for efficient short-limited next-claim traders. Extend to portfolios, UniversalPrior and InfraLI, and develop non-asymptotic geometric complexity.
- **↔ [`condensation`](condensation.md)** (`P1` · `partial`) — Anchors: [Condensation.lean](../../../RatiSLT/Phase/Condensation.lean), [Decisions.lean](../../../RatiSLT/Phase/Decisions.lean), [Visibility.lean](../../../RatiSLT/Phase/Visibility.lean), [Analytic.lean](../../../RatiSLT/Analytic.lean), [PhaseTransition.lean](../../../RatiSLTExamples/PhaseTransition.lean), [LearnablePart.lean](../../../Rati/Condensation/LearnablePart.lean)
  - *Question:* When do Bayesian phase transitions create shared observables for readers of a singular posterior?
  - *Next:* The bridge computes the learnable part, fixed-tolerance sample-size jumps and actual posterior report values. Extend these results to continuous reports or repeated draws on the same training data, with explicit error constants.
- **↔ [`human-values`](human-values.md)** (`P1` · `partial`) — Anchors: [ValueBias.lean](../../../RatiSLTExamples/ValueBias.lean), [ValueLearning.lean](../../../RatiSLTExamples/ValueLearning.lean), [Stages.lean](../../../RatiSLT/Phase/Stages.lean), [Decisions.lean](../../../RatiSLT/Phase/Decisions.lean), [Risk.lean](../../../RatiSLT/Phase/Risk.lean), [Risk.lean](../../../RatiSLT/Analytic/Risk.lean), [OntologySplitting.lean](../../../Rati/Values/OntologySplitting.lean)
  - *Question:* How do singular geometries and phase transitions affect reward identifiability, near-miss value generalization, and benign-vs-misaligned basin switches?
  - *Next:* Continuous confounding, rare-harm transitions, arbitrary finite Bayes trajectories with risk spikes and robust decisions from shared reports are proved. Determine which interventions resolve sign ambiguity and how to trade their cost against expected regret.
- **↔ `ml-models`** (`P2` · `none`) — Anchors: *(none)*
  - *Question:* Which theoretical theorems from SLT, Condensation, and Logical Induction yield sharp, falsifiable empirical targets on real neural networks?
  - *Next:* Parked until P1 theoretical bridges produce crisp empirical predictions.

## 4. Verified Headline Theorems

- [`FreeEnergy.free_energy_formula`](../../../vendor/slt/SLT/FreeEnergy.lean#L936) (`reach: broad`, `scope: general`) — Watanabe Main Theorem 6.2 in vendor/slt: asymptotic free energy expansion governed by RLCT lambda and multiplicity m.
- [`equations_of_state`](../../../vendor/slt/SLT/BayesGibbs.lean#L285) (`reach: broad`, `scope: general`) — Watanabe Main Theorem 6.3 in vendor/slt: Bayes/Gibbs generalization and training error equations of state.
- [`zetaFunction_meromorphic_continuation`](../../../vendor/slt/SLT/SingularIntegrals/Zeta.lean#L42) (`reach: broad`, `scope: general`) — Meromorphic continuation of Watanabe's zeta function with largest pole -lambda of order m.
- [`Blackwell.exponents_le_of_blackwellDominates`](../../../RatiSLT/Blackwell.lean#L46) (`reach: broad`, `scope: general`) — Blackwell garbling lowers the learning coefficient lambda or raises multiplicity m at equality.
- [`Batching.hasLLCExponentsOn_iid_iff`](../../../RatiSLT/Batching.lean#L34) (`reach: broad`, `scope: general`) — Fixed-size i.i.d. batching preserves both sublevel-volume exponents (lambda, m).
- [`Analytic.temperedCost_rate`](../../../RatiSLT/Analytic.lean#L95) (`reach: broad`, `scope: general`) — Canceling extensive free-energy terms yields exact in-probability posterior cost rates n^(lambda - lambda').
- [`Basin.restricted_posterior`](../../../RatiSLT/Phase/Basin.lean#L261) (`reach: broad`, `scope: finite`) — For disjoint measurable parameter basins the softmax of local free energies equals the posterior conditioned on their union.
- [`Phase/Risk.posterior_formula`](../../../RatiSLT/Phase/Risk.lean#L756) (`reach: broad`, `scope: finite`) — An almost-everywhere prior decomposition on overlapping regions yields exact total free energy and posterior weights with all local normalizations.
- [`Phase/Risk.exists_rate_iff`](../../../RatiSLT/Phase/Risk.lean#L394) (`reach: broad`, `scope: finite`) — For paired competitions a deterministic two-sided evidence-ratio rate exists exactly when all matched gaps have identical coefficient triples.
- [`Analytic/Risk.exists_pooledCost_rate_iff`](../../../RatiSLT/Analytic/Risk.lean#L230) (`reach: broad`, `scope: finite`) — With square-integrable contrasts, empirical posterior risk has a deterministic order exactly when the original and cost-weighted visible pairs agree on the RLCT and multiplicity shifts.
- [`Analytic/Risk.pooledCost_zero_iff`](../../../RatiSLT/Analytic/Risk.lean#L249) (`reach: broad`, `scope: finite`) — Risk vanishes in probability iff every visible reference has strictly higher tilted RLCT or a lower multiplicity at equality, even without a common rate.
- [`Analytic/Risk.temperedCost_rate_iff`](../../../RatiSLT/Analytic/Risk.lean#L451) (`reach: broad`, `scope: finite`) — In one parameter space, local SLT hypotheses on overlapping regions decide the global posterior decision rate.
- [`Analytic/Risk.risk_powerLog`](../../../RatiSLT/Analytic/Risk.lean#L605) (`reach: model`, `scope: finite`) — A sample-size-dependent loss schedule shifts the singular profiles of the numerator and denominator, potentially giving different leading components.
- [`ValueBias.fiberBox_full_iff`](../../../RatiSLTExamples/ValueBias.lean#L423) (`reach: model`, `scope: general`) — Predictive-law fibers admit every signed value assignment in the unit cube exactly when a signal-preserving sign symmetry reverses the selected coordinate.
- [`ValueLearning.moment_zero_iff`](../../../RatiSLTExamples/ValueLearning.lean#L47) (`reach: model`, `scope: general`) — For anisotropic crossing likelihoods a posterior monomial moment contracts iff it touches a coordinate attaining the minimum pole.
- [`ValueLearning.sign_vs_magnitude`](../../../RatiSLTExamples/ValueLearning.lean#L127) (`reach: model`, `scope: general`) — Under uniform crossing powers all randomized sign predictions have posterior error one half on every sample, yet optimal squared loss decays like the inverse logarithm.
- [`ValueLearning.no_common_rate`](../../../RatiSLTExamples/ValueLearning.lean#L255) (`reach: model`, `scope: general`) — Distinct equal-loss misspecified references can yield vanishing posterior squared value error without any common deterministic two-sided rate.
- [`ValueLearning.rare_harm_iff`](../../../RatiSLTExamples/ValueLearning.lean#L380) (`reach: model`, `scope: general`) — Under the specified loss schedule a basin of vanishing mass supplies asymptotically all posterior harm exactly for inverse temperatures strictly between one quarter and five quarters.
- [`Analytic.selection_iff`](../../../RatiSLT/Analytic.lean#L298) (`reach: broad`, `scope: finite`) — Almost-total posterior mass in probability requires beating every competitor by loss or, within a shared reference, by smaller RLCT then larger multiplicity. Necessity uses L² tied contrasts.
- [`Analytic.phaseLaw_iff`](../../../RatiSLT/Analytic.lean#L307) (`reach: broad`, `scope: general`) — With square-integrable tied contrasts the full pairwise loss, RLCT and multiplicity ordering holds exactly when equal-loss references agree almost surely.
- [`Analytic.uniform_posterior`](../../../RatiSLT/Analytic.lean#L369) (`reach: broad`, `scope: finite`) — Empirical scores give simultaneous two-sided bounds for all nonnegative posterior expectations, all additive energy shifts and all temperatures on a compact positive interval.
- [`Analytic.joint`](../../../RatiSLT/Analytic.lean#L214) (`reach: broad`, `scope: finite`) — Joint centered log odds converge on the square-root scale to a Gaussian with the covariance of the reference log likelihood contrasts.
- [`Joint.total_limit`](../../../RatiSLT/Phase/Joint.lean#L302) (`reach: broad`, `scope: finite`) — The global empirical free energy gain over an optimal reference converges after square-root scaling to the maximum of the tied Gaussian coordinates.
- [`Joint.confidence_limit`](../../../RatiSLT/Phase/Joint.lean#L432) (`reach: broad`, `scope: finite`) — When a posterior question splits distinct optimal references, every interior confidence threshold has the same limiting probability given by two Gaussian maxima.
- [`Joint.chance_pos_iff`](../../../RatiSLT/Phase/Visibility.lean#L366) (`reach: broad`, `scope: finite`) — Positive probability of beating all distinct tied references is equivalent to a log likelihood vertex modulo almost-sure equality, including singular covariance.
- [`Analytic.vanishes_iff`](../../../RatiSLT/Analytic.lean#L241) (`reach: broad`, `scope: finite`) — A basin retains posterior support exactly when it has minimal loss, a vertex reference and an optimal singularity type within that reference.
- [`Transition.sample_size_bracket`](../../../RatiSLT/Phase/Transition.lean#L498) (`reach: broad`, `scope: finite`) — A fixed small loss gap gives opposite high-confidence decisions at two explicit sample sizes. The second-order inversion includes pure multiplicity gaps.
- [`Phase/Decisions.solvable_iff`](../../../RatiSLT/Phase/Decisions.lean#L105) (`reach: broad`, `scope: finite`) — Even changing randomized policies on noisy empirical posterior draws have vanishing regret under every allowed completion iff each possible report admits a common optimal action.
- [`Phase/Decisions.positive_gain_iff`](../../../RatiSLT/Phase/Decisions.lean#L309) (`reach: broad`, `scope: finite`) — Two horizons of the same loss-offset model yield a positive Bayes value gap iff no fixed action is optimal for every target label.
- [`Phase/Decisions.question_energy`](../../../RatiSLT/Phase/Decisions.lean#L377) (`reach: broad`, `scope: finite`) — The resampling energy of a question bounds the lowest reader payoff change across arbitrary sample sizes, even in a switching window.
- [`PhaseTransition.decision_gain_iff`](../../../RatiSLTExamples/PhaseTransition.lean#L417) (`reach: model`, `scope: finite`) — Exact criterion for a positive gain by the least informed posterior reader between explicit normal-crossing horizons.
- [`PhaseTransition.robust_choice_iff`](../../../RatiSLTExamples/PhaseTransition.lean#L518) (`reach: model`, `scope: finite`) — One robust choice is jointly learnable iff a global action works or all readers pass the multiplicity-corrected threshold and each label fiber admits a common action.
- [`Stages.expect_zero_iff`](../../../RatiSLT/Phase/Stages.lean#L56) (`reach: broad`, `scope: finite`) — Along arbitrary horizon paths, high probability comparison of energy differences reduces vanishing empirical posterior risk to a deterministic profile test even for growing costs and changing priors.
- [`Stages.stages_iff`](../../../RatiSLT/Phase/Stages.lean#L391) (`reach: broad`, `scope: finite`) — Simultaneous posterior absolute error vanishes at a finite list of horizons of one fixed-offset experiment iff each requested value agrees on every optimal basin at its stage.
- [`Stages.edge`](../../../RatiSLT/Phase/Stages.lean#L509) (`reach: broad`, `scope: finite`) — A quadratic loss design exposes all distinct learning coefficients in order, with exact adjacent transitions and multiplicity-dependent tie thresholds.
- [`Stages.risk_zero_iff`](../../../RatiSLT/Phase/Stages.lean#L627) (`reach: broad`, `scope: finite`) — With vanishing within-basin costs and arbitrary actions, optimal posterior risk vanishes iff the whole surviving stratum admits arbitrarily good common actions.
- [`ValueLearning.trajectory`](../../../RatiSLTExamples/ValueLearning.lean#L563) (`reach: model`, `scope: finite`) — Fixed misspecified singular models realize any prescribed finite sequence of squared-loss Bayes actions to arbitrary accuracy on one stream with high probability.
- [`ValueLearning.spikes`](../../../RatiSLTExamples/ValueLearning.lean#L725) (`reach: model`, `scope: finite`) — Simultaneously between every two visits to unequal values the optimal squared risk exceeds a positive floor, even as it vanishes at the visits.
- [`Temperature.root_spec`](../../../RatiSLT/Phase/Temperature.lean#L335) (`reach: broad`, `scope: general`) — Concave tight residuals localize a unique sample-dependent temperature crossing with high probability on a positive compact interval.
- [`Analytic.root_correction`](../../../RatiSLT/Analytic.lean#L866) (`reach: broad`, `scope: finite`) — A log-sized loss advantage gives a multiplicity correction and a first stochastic correction to the critical inverse temperature.
- [`Analytic.waic_limit`](../../../RatiSLT/Analytic.lean#L497) (`reach: broad`, `scope: general`) — At unit inverse temperature the expected reference-centered WAIC on the total sample scale converges to the local RLCT.
- [`Shape.stochastic`](../../../RatiSLTExamples/NormalCrossing.lean#L268) (`reach: model`, `scope: general`) — Powered normal crossings with arbitrary dimension and prior order have genuinely random empirical free energy at every sample size at least two.
- [`PhaseTransition.free_energy_formula`](../../../RatiSLTExamples/PhaseTransition.lean#L45) (`reach: model`, `scope: general`) — Complete Watanabe weak-limit formula for a singular product raised to power k+1 with prior order 2r, RLCT (r+1/2)/(k+1) and multiplicity equal to dimension.
- [`PhaseTransition.moment_rate`](../../../RatiSLTExamples/PhaseTransition.lean#L65) (`reach: model`, `scope: general`) — The posterior 2t-th moment of the product coordinate has two-sided rate n^(-t/(k+1)) in probability.
- [`PhaseTransition.sample_size_bracket`](../../../RatiSLTExamples/PhaseTransition.lean#L208) (`reach: model`, `scope: finite`) — Two fixed misspecified singular basins undergo a high-probability sample-size switch at the predicted two-term scale.
- [`PhaseTransition.logistic_transition`](../../../RatiSLTExamples/PhaseTransition.lean#L237) (`reach: model`, `scope: finite`) — The posterior of a product competing with its square has a logistic limit around the random crossing near beta = 1/4.
- [`PhaseTransition.midpoint_vanishes`](../../../RatiSLTExamples/PhaseTransition.lean#L648) (`reach: model`, `scope: finite`) — A lower-RLCT basin favored in expected log odds against both competitors still disappears from the three-basin posterior.
- [`Phase/Settlement.summable_prob_le`](../../../RatiSLT/Phase/Settlement.lean#L86) (`reach: broad`, `scope: general`) — A marginal lower bound by a nonsummable sequence outside probability δ bounds the outer probability of pathwise summability by δ for arbitrarily dependent dates.
- [`Phase/Exchangeability.zero_one`](../../../RatiSLT/Phase/Exchangeability.lean#L111) (`reach: broad`, `scope: general`) — Events invariant under finite permutations of iid observations have outer probability zero or one, without measurability of the event.
- [`Phase/Exchangeability.failure_of_upper_rate`](../../../RatiSLT/Phase/Exchangeability.lean#L368) (`reach: broad`, `scope: general`) — For any summable discount in the unit interval, a bounded measurable symmetric process of that order converges to zero on every path yet permits unbounded settled gains almost surely.
- [`Phase/Exchangeability.criterion_iff`](../../../RatiSLT/Phase/Exchangeability.lean#L494) (`reach: broad`, `scope: general`) — Current disclosure quotes satisfy the logical-inductor criterion for efficient next-claim orders with a uniform short limit iff the nonnegative discount series converges.
- [`Phase/Concentration.ae_sublog`](../../../RatiSLT/Phase/Concentration.lean#L215) (`reach: broad`, `scope: general`) — Independent sub-Gaussian increments have squared standardized partial sums almost surely sublogarithmic by a maximal estimate on dyadic blocks.
- [`Phase/Pathwise.residual_control`](../../../RatiSLT/Phase/Pathwise.lean#L451) (`reach: broad`, `scope: finite`) — On finite data alphabets the empirical free-energy remainder is eventually bounded almost surely by a constant plus an explicit multiple of a common count error.
- [`Phase/Pathwise.anytime_posterior`](../../../RatiSLT/Phase/Pathwise.lean#L428) (`reach: broad`, `scope: finite`) — One finite-alphabet confidence event controls every date and temperature with n beta at least two, every finite competition and every nonnegative posterior query. The bound depends on the worst local constant and common counts.
- [`Analytic/Tempering.tempered_free_energy`](../../../RatiSLT/Analytic/Tempering.lean#L509) (`reach: broad`, `scope: general`) — If beta tends to zero and n beta diverges in probability, the empirical free energy has the population Laplace constant after subtracting the empirical loss and both logarithmic penalties at scale n beta.
- [`Analytic/Tempering.logCenter_odds`](../../../RatiSLT/Analytic/Tempering.lean#L642) (`reach: broad`, `scope: finite`) — At beta log n tending to a positive constant the effective log-log coefficient is lambda + m - 1. At a critical tie the posterior odds retain the ratio of Laplace amplitudes.
- [`Valid.unique_iff`](../../../RatiSLT/Analytic/WBIC.lean#L272) (`reach: broad`, `scope: general`) — The empirical Gibbs mean matches the free energy with normalized prior at exactly one inverse temperature in (0,1) iff total training loss varies modulo prior-null sets.
- [`Tempering.generalization_limit`](../../../RatiSLT/Analytic/WBIC.lean#L401) (`reach: broad`, `scope: general`) — Both Gibbs excesses multiplied by n beta tend to the RLCT throughout the vanishing-temperature regime with diverging effective sample size.
- [`Analytic/WBIC.wbic_iff`](../../../RatiSLT/Analytic/WBIC.lean#L436) (`reach: broad`, `scope: general`) — WBIC excess per log n converges to lambda/a iff beta log n converges to a for any positive a, including data-dependent choices.
- [`Analytic/WBIC.optimal_consistent`](../../../RatiSLT/Analytic/WBIC.lean#L814) (`reach: broad`, `scope: general`) — The optimal inverse temperature is unique with probability tending to one and beta-star log n tends to one in probability.
- [`Analytic/WBIC.estimator_consistent`](../../../RatiSLT/Analytic/WBIC.lean#L822) (`reach: broad`, `scope: general`) — Watanabe 2013 equation (22) recovers the RLCT in probability from two empirical Gibbs posteriors at distinct inverse-logarithmic temperatures.
- [`Analytic/WBIC.recovery_consistent`](../../../RatiSLT/Analytic/WBIC.lean#L852) (`reach: broad`, `scope: general`) — Three empirical free energies at effective sample sizes t, t^2 and t^3 with t = n^a and 0 < a < 1/3 recover multiplicity exactly with high probability and consistently estimate the RLCT and amplitude.
- [`Analytic/WBIC.recovery_strong`](../../../RatiSLT/Analytic/WBIC.lean#L865) (`reach: broad`, `scope: finite`) — The three-energy estimators converge almost surely on a finite observation alphabet, simultaneously for all admissible powers.
- [`Analytic/WBIC.predict_posterior`](../../../RatiSLT/Analytic/WBIC.lean#L784) (`reach: broad`, `scope: finite`) — Three temperatures per basin suffice for asymptotically sharp posterior predictions at any adaptive diverging effective sample size up to the largest calibration size, uniformly over nonnegative queries and shifts.
- [`Analytic/Risk.pooledCost_settled`](../../../RatiSLT/Analytic/Risk.lean#L276) (`reach: broad`, `scope: finite`) — A single matching visible pair crossing the nonsummability threshold suffices for a one-share exploit almost surely on any iid realization, without a common risk rate.
- [`Analytic/Risk.pooledCost_boundary`](../../../RatiSLT/Analytic/Risk.lean#L374) (`reach: broad`, `scope: finite`) — With finite observations and exposed minimum-loss references, a matching pair passes the series test iff settled exploitation is possible, subject to an exponential moment bound on the summable unit-gap side.
- [`Analytic/Risk.riskShare_iff`](../../../RatiSLT/Analytic/Risk.lean#L563) (`reach: model`, `scope: finite`) — At moving loss offsets one component incurs asymptotically all posterior risk iff its cost-weighted profile beats every rival.
- [`Analytic/Risk.risk_boundary`](../../../RatiSLT/Analytic/Risk.lean#L762) (`reach: model`, `scope: finite`) — For empirical signal models the separately optimized numerator and denominator determine a sharp disclosure boundary with a temperature condition only at a potentially summable unit gap.
- [`EmpiricalMarket.mixed_market`](../../../RatiSLTExamples/EmpiricalMarket.lean#L106) (`reach: model`, `scope: general`) — In conflicting dimensions d+2 the risk can vanish without a common order, yet one reference suffices for almost sure exploitation exactly at d=0 under the stated temperature condition.
- [`EmpiricalMarket.criterion`](../../../RatiSLTExamples/EmpiricalMarket.lean#L326) (`reach: model`, `scope: general`) — Weighted normal crossings give distinct thresholds in inverse temperature for posterior concentration, the short-limited disclosure criterion and attribution of posterior risk.
- [`InductionEvidence.optimum`](../../../RatiSLT/InductionEvidence.lean#L75) (`reach: broad`, `scope: general`) — Optimal surviving market capital equals partition-function ratio Z(0)/Z(n) = Theta(n^lambda (log n)^(1-m)).
- [`InductionThreshold.threshold`](../../../RatiSLT/InductionThreshold.lean#L64) (`reach: broad`, `scope: general`) — Unbounded settled gains at scale n^r occur for r*(lambda_g - lambda) < 1 or equality with multiplicity change at least -1.
- [`InductionReuse.speedup_iff`](../../../RatiSLT/InductionReuse.lean#L39) (`reach: broad`, `scope: general`) — Exact condition for amortized concept-restricted search to achieve vanishing relative query cost.
- [`ProductCoin.batch_exponents`](../../../RatiSLTExamples/ProductCoin.lean#L43) (`reach: example`, `scope: finite`) — Product coin with excess loss (prod w_i)^2 has RLCT 1/2 and multiplicity d+1.

## 5. Relevant Frontiers

- **`p1-slt-for-theory`** (`P1` · `open` · owner: unassigned) — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT
  - *Done when:* Track A is proved for finite competition, posterior readers, agreement of cost rates across visible references, singular value/bias confounding with successive decision switches, incomplete-preference decisions from shared reports, empirical settlement thresholds under explicit tail conditions, anytime error bounds, WBIC calibration and posterior prediction from three free energies. NormalCrossing, PhaseTransition, ValueBias, ValueLearning and EmpiricalMarket give unconditional witnesses. Track B remains open. Construct non-asymptotic complexity from multiplier ideals, sublevel filtrations or tropical geometry and use it in LogicalInduction (UniversalPrior or InfraLI).
  - *Anti-goals:* Zero 1D binary tanh/DiscountProbe micro-files; do not model contemporary neural architectures purely for their own sake unless required to unlock a theoretical bridge.
- **`p2-empirical-ml`** (`P2` · `parked` · owner: unassigned) — Empirical ML & neural-network targets
  - *Done when:* Unparked only after P1 fronts identify specific, falsifiable empirical targets where experiments resolve genuine theoretical uncertainty.
  - *Anti-goals:* Do not write ad-hoc ML benchmarks before theory specifies what to measure.

## 6. Pruning History & Queue

- **`docs-micro-sprawl`** (`done`, ~299 files) — Archived at archive/pre-prune-2026-12-29; README.md, docs/SLT.md, docs/CONDENSATION_SYNTHESIS.md refreshed.
- **`ratislt-discount-probe`** (`done`, ~1676 files) — Archived at archive/pre-prune-2026-12-29; kept 49 core SLT + Induction* bridge files and rewrote tools/CheckSLT.lean.
