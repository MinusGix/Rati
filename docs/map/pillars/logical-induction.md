# Logical Induction, Online Calibration & Infra-RL (`logical-induction`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `foundational` · **Core:** 144 files (85,672 L, avg 595 L/file) · **Sprawl:** 0 files (cap 0)

**Summary:** Complete R-free Garrabrant et al. logical induction over arbitrary ordered fields (Q); Sperner/Brouwer/Kakutani/GND existence; executable log-free MWU & Blackwell market makers; 1D defensive forecasting, bandits, performative multicalibration & omniprediction; Bid-Ask Infra-LI, Infra-Stochastic games, Q-exact CFR & Infra-CFR; Cesaro Aumann CE; Doob upcrossings & Q-exact logarithmic Solomonoff; predictor-trader co-training & prior wrappers; ideal-inductor dichotomy, forced market filters & unanswerable-question disagreement thresholds; adaptive policy existence & separation, polymorphic compactness, universal schedule characterization, clocked poly-time traders, exact Q Infra-minimax, and early concept-to-market bridges.

**Main gaps:** Dynamic concept/feature discovery replacing pre-fixed [Fintype i] critic lists; computable multi-claim coherent markets (DefensiveLI is 1D only); dramatic SLT integration (empirical free energy, phase transitions, non-asymptotic complexity geometry); stitching adaptive episodic Infra-RL concentration.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Logical Induction, Online Calibration & Infra-RL"]
    A0["● solid: Core axioms, existence, adaptive & universal criteria"]
    P --> A0
    A1["◐ thin: Markets in general, exploitation & caution"]
    P --> A1
    A2["● solid: Executable online markets, omniprediction & Infra-RL"]
    P --> A2
    A3["◐ thin: Concept formation & feature discovery for LI efficiency"]
    P --> A3
    A4["○ understudied: Singular learning geometry inside logical induction"]
    P --> A4
    B0["Singular Learning Theory (partial)"]
    P --> B0
    B1["Condensation & Shared Concepts (partial)"]
    P --> B1
    B2["Human Values, Representation & Alignment (partial)"]
    P --> B2
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Singular learning geometry inside logical induction** (`slt-complexity`) | `○ understudied` | **P1** | Deterministic population Gibbs Z(0)/Z(n) capital duality and RLCT settled-gain phase boundary (RatiSLT/Induction*). | Empirical free energy and competing-singularity phases are available in RatiSLT.Phase. Their use for beliefs inside UniversalPrior and InfraLI remains open, as does a non-asymptotic multiplier-ideal or tropical complexity measure. |
| **Markets in general, exploitation & caution** (`markets-in-general`) | `◐ thin` | **P1** | One notion of a market that clears (Market/Basic) covering weighings, trackers and finite logical inductors (Market/Instances), bounds on watched exploiters and areas and limits of any protection (Market/Exploitation), infinite lists and discovered areas (Market/EveryArea), fair bets as beliefs and silent hypotheses (Market/Beliefs), prices that change by thinking (Market/Thinking), any number of open questions at once (Market/ManyQuestions), conditional prices given every claim, also with the price 0 (Market/Quotes), learning from surprises by Bayes' rule on average (Market/Surprises), a logical inductor that is coherent on every day (LogicalInduction/CoherentInductor), acting on unrefuted hypotheses with its price (Market/Caution), and geometric choice as a veto (Market/Veto). | Computable prices for infinite lists and for many claims at once, a good procedure for discovering areas, exploiters who influence payoffs, acts that change what is observed, and caution built into prices (bid-ask). |
| **Concept formation & feature discovery for LI efficiency** (`concept-efficiency`) | `◐ thin` | **P1** | Clocked poly-time ForecastCriterion/ForecastRouting, finite partition ConceptInductor/ConceptTraining, LemmaReuse, RestrictedContextMarket, and deterministic-Gibbs RatiSLT/InductionConcept. | Still operates on pre-fixed finite partitions/tables rather than discovering compressed ExpressibleFeatures dynamically; no general exploitation-vs-compression trade-off linking Condensation/SLT slow modes to trader bases. |
| **Core axioms, existence, adaptive & universal criteria** (`core-and-existence`) | `● solid` | **P2** | Full R-free Garrabrant et al. suite, Sperner/Brouwer/Kakutani existence, ideal-inductor dichotomy, forced market filters, unanswerable gap threshold, adaptive policy existence/separation, polymorphic compactness, universal schedule iff. | Existence relies on noncomputable Classical.choose + FiniteProjectionStream; computable multi-claim coherent markets remain open. |
| **Executable online markets, omniprediction & Infra-RL** (`online-and-infra`) | `● solid` | **P2** | Log-free MWU, Blackwell approachability, 1D defensive/performative multicalibration, Bid-Ask Infra-LI, Q-exact CFR/InfraCFR, Cesaro Aumann CE, Q-exact log-Solomonoff, co-training & prior wrappers, ExactInfra. | Computable DefensiveLI is 1D only; online/omniprediction bounds fix [Fintype i]; EpisodicInfraRL tabular Chebyshev and adaptive regret halves are not yet stitched. |

## 3. Cross-Pillar Bridges

- **↔ [`slt`](slt.md)** (`P1` · `partial`) — Anchors: [InductionEvidence.lean](../../../RatiSLT/InductionEvidence.lean), [InductionThreshold.lean](../../../RatiSLT/InductionThreshold.lean), [InductionQuery.lean](../../../RatiSLT/InductionQuery.lean), [InductionProduct.lean](../../../RatiSLTExamples/InductionProduct.lean)
  - *Question:* How do singular learning geometry (RLCT, Watanabe free energy, phase transitions, multiplier ideals / tropicalization) reshape Logical Induction, universal priors, and belief formation?
  - *Next:* Extend deterministic Gibbs Induction* in two directions: (A) stochastic empirical SLT.FreeEnergy & competing-singularity belief phase transitions inside UniversalPrior/InfraLI; (B) non-asymptotic multiplier-ideal / sublevel-filtration / tropical complexity measures replacing discrete prefix length.
- **↔ [`condensation`](condensation.md)** (`P1` · `partial`) — Anchors: [CommonKnowledge.lean](../../../Rati/Condensation/CommonKnowledge.lean), [ConceptMarket.lean](../../../Rati/Condensation/ConceptMarket.lean), [ConceptTransfer.lean](../../../Rati/Condensation/ConceptTransfer.lean), [ContextLearning.lean](../../../Rati/Condensation/ContextLearning.lean), [ConceptInductor.lean](../../../Rati/Bridge/ConceptInductor.lean), [LemmaReuse.lean](../../../Rati/Bridge/LemmaReuse.lean)
  - *Question:* How does concept formation / condensation make Logical Induction computationally efficient by discovering compact reusable ExpressibleFeatures?
  - *Next:* Push beyond finite partition tables in ConceptTransfer/ContextLearning to connect Condensation (Approximate / Transfer / LearnablePart / spectral slow modes) directly into LogicalInduction (Features / BudgetedOnline / Omniprediction / CoTrainedLIA) with provable exploitation-vs-compression bounds.
- **↔ [`human-values`](human-values.md)** (`P1` · `partial`) — Anchors: [BoundedReflectiveValues.lean](../../../Rati/Values/BoundedReflectiveValues.lean), [ReflectiveExtrapolation.lean](../../../Rati/Values/ReflectiveExtrapolation.lean), [StochasticReflectiveEquilibria.lean](../../../Rati/Values/StochasticReflectiveEquilibria.lean), [AsymmetricSharedOntologies.lean](../../../Rati/Values/AsymmetricSharedOntologies.lean), [EpistemicCalibration.lean](../../../Rati/Bridge/EpistemicCalibration.lean), [IrrationalityInfra.lean](../../../Rati/Bridge/IrrationalityInfra.lean)
  - *Question:* How should an embedded agent reason under logical and normative uncertainty about incomplete, reflective human values and near-miss alignment?
  - *Next:* Connect ValueExtension, OriginalJudge, and partially shared ontology splitting with LogicalInduction (GapThreshold, PerformativeOmniprediction, ReflectiveOracle) for non-adversarial asymmetric-intelligence cooperation and persistent normative disagreement.

## 4. Verified Headline Theorems

- [`lia_is_logical_inductor`](../../../Rati/LogicalInduction/Construction.lean#L549) (`reach: broad`, `scope: general`) — Algebraic LIA construction resists every trader in an abstract efficiency class over any ordered field.
- [`Dichotomy.no_market_iff`](../../../Rati/LogicalInduction/Dichotomy.lean#L419) (`reach: broad`, `scope: general`) — Exact dichotomy: either infinitely many distinguishable worlds stay open (one causal trader beats every market) or uncertainty turns finite.
- [`GapThreshold.honest_close`](../../../Rati/LogicalInduction/GapThreshold.lean#L1034) (`reach: broad`, `scope: general`) — Unanswerable daily fraction u is the exact supremum of lasting disagreement between two watched markets.
- [`Universal.unrestricted_iff`](../../../Rati/LogicalInduction/Universal.lean#L122) (`reach: broad`, `scope: general`) — Exact three-condition characterization of markets resisting all unrestricted trading schedules over any ordered field.
- [`Adaptive.exists_market`](../../../Rati/LogicalInduction/Adaptive.lean#L113) (`reach: broad`, `scope: general`) — One market simultaneously resists any countable sequence of adaptive history-dependent policies.
- [`CompactMarket.market_iff`](../../../Rati/LogicalInduction/CompactMarket.lean#L48) (`reach: broad`, `scope: general`) — Polymorphic compactness criterion for existence of protected markets over arbitrary claim/world spaces.
- [`ForecastCriterion.criterion`](../../../Rati/LogicalInduction/ForecastCriterion.lean#L84) (`reach: broad`, `scope: finite`) — Exact equivalence between polynomial-time logical induction protection, prediction games, and bounded wagers.
- [`ExactInfra.chu_exact_minimax_rat`](../../../Rati/LogicalInduction/ExactInfra.lean#L73) (`reach: broad`, `scope: finite`) — Zero-gap exact rational minimax saddle points for InfraDist and CartesianFrame without R.
- [`walley_envelope_isBidAskLI`](../../../Rati/LogicalInduction/Imprecise.lean#L422) (`reach: broad`, `scope: general`) — Any Knightian credal envelope forms a Bid-Ask logical inductor unexploitable against all traders.
- [`performative_defensive_multicalibration_rat`](../../../Rati/LogicalInduction/PerformativeOmniprediction.lean#L439) (`reach: broad`, `scope: finite`) — Computable Q-exact defensive forecasting achieves multicalibration against reactive adversaries.
- [`approx_nash_exists_rat`](../../../Rati/LogicalInduction/ReflectiveOracle.lean#L1124) (`reach: broad`, `scope: finite`) — Constructive R-free approximate Nash equilibria over Q via Sperner's lemma.
- [`cfr_converges_to_eps_nash_rat`](../../../Rati/LogicalInduction/ExtensiveCFR.lean#L1196) (`reach: broad`, `scope: finite`) — Zero-Sperner executable Q-exact CFR converges to epsilon-Nash in imperfect-information extensive games.
- [`solomonoff_expected_log_mistakes_rat`](../../../Rati/LogicalInduction/Randomness.lean#L890) (`reach: broad`, `scope: general`) — Purely rational O(log(1/w)/eps^2) expected Solomonoff mistake bound without R or Real.log.
- [`LemmaReuse.robust_iff`](../../../Rati/Bridge/LemmaReuse.lean#L94) (`reach: broad`, `scope: finite`) — Exact characterization of when a stored summary suffices for optimal lemma-purchase decisions across arbitrary future block distributions.
- [`Clears.growth_le`](../../../Rati/Market/Basic.lean#L124) (`reach: broad`, `scope: general`) — In any market whose prices never create wealth, no trader's wealth grows by more than the inverse of its share, whatever is traded and however prices are made.
- [`Clears.growth_from_le`](../../../Rati/Market/Basic.lean#L163) (`reach: broad`, `scope: general`) — With a tax of 1 / (t + 2)^2 that is handed out again, the same holds from every round m on, at the price of a factor (m + 1)(m + 2).
- [`weighing_clears`](../../../Rati/Market/Basic.lean#L253) (`reach: broad`, `scope: general`) — Every rule that multiplies weights and divides by their average is a market that clears, so Bayes' rule and multiplicative weights share one regret bound.
- [`Instances.isLogicalInductorStream_of_clears`](../../../Rati/Market/Instances.lean#L61) (`reach: broad`, `scope: general`) — Prices at which finitely many budgeted traders cannot win together in any plausible world are a logical inductor for those traders.
- [`Exploitation.guarded_profit_le`](../../../Rati/Market/Exploitation.lean#L233) (`reach: broad`, `scope: general`) — For smooth exploiters that may join over time some forecaster limits what each can ever gain, in terms of its own trading volume and the logarithm of its share.
- [`EveryArea.exists_unbiased_in_every_area`](../../../Rati/Market/EveryArea.lean#L210) (`reach: broad`, `scope: general`) — One forecaster is unbiased in every area on an infinite list, at all scales. An area pays the logarithm of its share, so its description length if shares follow a language.
- [`EveryArea.discovered_profit_le`](../../../Rati/Market/EveryArea.lean#L268) (`reach: broad`, `scope: general`) — Whatever procedure proposes new exploiters while the forecaster is at work, the one proposed in round j gains little from then on, at the price of log((j + 1)(j + 2)).
- [`Exploitation.exists_unbiased_everywhere`](../../../Rati/Market/Exploitation.lean#L326) (`reach: broad`, `scope: general`) — Some forecaster is nowhere badly biased on a given finite list of areas. The bound for each area depends on its own size.
- [`Exploitation.unwatched_wins`](../../../Rati/Market/Exploitation.lean#L393) (`reach: broad`, `scope: general`) — For every forecaster there is a smooth exploiter that wins 1/2 in every round for some payoffs, so what is not watched is not protected. One fixed threshold rule does this to all forecasters.
- [`Caution.never_very_bad`](../../../Rati/Market/Caution.lean#L202) (`reach: broad`, `scope: general`) — Acting only when every unrefuted hypothesis approves avoids every bad act, including the first, with probability at least 1 - delta.
- [`Caution.price_of_caution`](../../../Rati/Market/Caution.lean#L419) (`reach: broad`, `scope: general`) — A false hypothesis holds such an agent back in only about log(1 / delta) rounds on average, if the outcomes meanwhile tell it from the truth.
- [`Beliefs.clearing_is_bayes`](../../../Rati/Market/Beliefs.lean#L132) (`reach: broad`, `scope: general`) — If traders make fair bets and no outcome creates wealth, then prices are the average belief and wealth changes by Bayes' rule. The beliefs may depend on the prices.
- [`Beliefs.area_loss_le`](../../../Rati/Market/Beliefs.lean#L269) (`reach: broad`, `scope: general`) — Hypotheses may be silent. All together predict about as well as each one in the rounds in which it speaks, whatever happens in the others.
- [`Beliefs.mixture_sacrifices`](../../../Rati/Market/Beliefs.lean#L336) (`reach: broad`, `scope: finite`) — A Bayesian mixture of two complete hypotheses forecasts worse and worse in every third round although one of them is right there. If each speaks only where it is good, this does not happen.
- [`Thinking.exists_steady_pricer`](../../../Rati/Market/Thinking.lean#L549) (`reach: broad`, `scope: general`) — For any list of smooth plans some prices, kept over many days without any observation, change so that no plan earns more than about the square root of the number of questions, however many days are spent on them.
- [`Thinking.exists_thinking_pricer`](../../../Rati/Market/Thinking.lean#L619) (`reach: broad`, `scope: general`) — For some such prices also the price of every question that is never answered converges.
- [`Unbeatable.exists_unbeatable`](../../../Rati/Math/Unbeatable.lean#L189) (`reach: broad`, `scope: general`) — For any demand that varies continuously with the prices, some prices in a compact convex set leave it no gain at whatever prices from the set come next, for any number of claims, also infinitely many.
- [`ManyQuestions.many_questions`](../../../Rati/Market/ManyQuestions.lean#L473) (`reach: broad`, `scope: general`) — One rule keeps prices on any number of open questions at once, inside what is still possible on every day. Each claim's price moves a bounded amount in total and converges, and no strategy on a list earns more than a constant plus a small part of its squared gains.
- [`Joint.quotes_earned_le`](../../../Rati/Market/Quotes.lean#L471) (`reach: broad`, `scope: general`) — A market can also quote a price for every claim given every other claim, as a limit of ordinary conditional probabilities where the condition has the price 0. Nobody who bets under a condition gains much while the condition is possible, whatever its price.
- [`Joint.learning_from_surprises`](../../../Rati/Market/Surprises.lean#L396) (`reach: broad`, `scope: general`) — Learning follows Bayes' rule on average, in every direction that somebody on a list watches, however unlikely the evidence seemed. Conditional prices move a bounded amount in total and converge, also given claims with the price 0.
- [`Joint.any_answer_fits`](../../../Rati/Market/Surprises.lean#L500) (`reach: broad`, `scope: general`) — The prices of one day do not say what to believe given a possible claim with the price 0. Everything is allowed that fits the worlds in which it is true.
- [`Surprises.surprises_teach`](../../../Rati/Market/Surprises.lean#L652) (`reach: broad`, `scope: general`) — The evidence may be as surprising as one likes on every day, and the prices still learn from it by Bayes' rule on average.
- [`CoherentInductor.exists_coherent_inductor`](../../../Rati/LogicalInduction/CoherentInductor.lean#L423) (`reach: broad`, `scope: general`) — For every efficiency class there is a logical inductor over the reals whose prices are averages over the plausible worlds on every day, and not only in the limit.
- [`Veto.expected_harm_le`](../../../Rati/Market/Veto.lean#L187) (`reach: broad`, `scope: general`) — With weights by Bayes' rule and choice by geometric average, the expected logarithmic loss under the true hypothesis is in every round at most that of a safe act divided by the starting weight of the truth.
- [`Veto.price_of_veto`](../../../Rati/Market/Veto.lean#L266) (`reach: broad`, `scope: general`) — A false warning stops such an agent for a number of rounds that grows only with the logarithm of the size of the disaster it warns of, if outcomes tell it from the truth.
- [`Caution.hidden_danger`](../../../Rati/Market/Caution.lean#L432) (`reach: broad`, `scope: general`) — A danger that leaves no trace in what is observed while holding back can hold the cautious agent back for ever.

## 5. Relevant Frontiers

- **`p1-human-values`** (`P1` · `open` · owner: unassigned) — Human values: partial alignment, incomplete preferences & reflection
  - *Done when:* General polymorphic Lean theorems (scope: general/finite, reach: broad/model) across three tracks: (1) partial-alignment robustness against near misses, indifferent harm, multi-step leaks, and extra foreign values beyond log-scalar utilities; (2) incomplete/partial-preorder decision & bargaining theory without forced scalarization; (3) open-ended reflection & ontology-splitting value stability bridged into at least two other pillars.
  - *Anti-goals:* Do not reduce human values to 2-state numerical toys or assume fixed scalar utilities everywhere without studying where scalarization fails.
- **`p1-slt-for-theory`** (`P1` · `open` · owner: unassigned) — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT
  - *Done when:* Track A is proved for finite competition and posterior readers, with unconditional singular witnesses in NormalCrossing and PhaseTransition. Track B remains open. Construct non-asymptotic complexity from multiplier ideals, sublevel filtrations or tropical geometry and use it in LogicalInduction (UniversalPrior or InfraLI).
  - *Anti-goals:* Zero 1D binary tanh/DiscountProbe micro-files; do not model contemporary neural architectures purely for their own sake unless required to unlock a theoretical bridge.
- **`p1-concepts-for-li`** (`P1` · `open` · owner: unassigned) — Concept formation & condensation for Logical Induction efficiency
  - *Done when:* General bridge theorems connecting Condensation (Approximate / Transfer / LearnablePart / spectral slow modes) to LogicalInduction (Features / BudgetedOnline / Omniprediction / CoTrainedLIA), replacing pre-fixed [Fintype i] critic lists with dynamically condensed feature bases and bounding the resulting exploitation/regret gap.
  - *Anti-goals:* No 2-bit noisy-parity, Bernoulli-factory, or 100-line micro-file sprawl chains.
- **`p1-when-game-theory-applies`** (`P1` · `open` · owner: unassigned) — Endogenous boundaries & the validity limits of game theory
  - *Done when:* General theorems deriving player boundaries/lineages from Patterns/Physics dynamics into Bargaining (Splitting / CarvingInvariance / HierarchicalROSE / NTUContact), unifying the validity/failure regimes, and extending bargaining to bounded logical-inductor and incomplete-value agents.
  - *Anti-goals:* Do not assume fixed player sets Fin n when the core question is how parties emerge or split.
- **`p2-lesswrong-frontiers`** (`P2` · `open` · owner: unassigned) — Broader LessWrong / alignment formalizations
  - *Done when:* General polymorphic formulations cleanly wired into existing pillars rather than isolated standalone toys.
  - *Anti-goals:* Avoid shallow transcriptions of informal posts without surfacing hidden assumptions and sharp counterexamples.
- **`p2-empirical-ml`** (`P2` · `parked` · owner: unassigned) — Empirical ML & neural-network targets
  - *Done when:* Unparked only after P1 fronts identify specific, falsifiable empirical targets where experiments resolve genuine theoretical uncertainty.
  - *Anti-goals:* Do not write ad-hoc ML benchmarks before theory specifies what to measure.

## 6. Pruning History & Queue

- **`li-bridge-micro-wave`** (`done`, ~1329 files) — Archived at archive/pre-prune-2026-12-29; kept 81 genuinely general Rati/* files (Forecast*/Bit*, Universal, Adaptive, CompactMarket, ExactInfra, Concept*/LemmaReuse, RationalMinimax/Stiemke, RestrictedContext*), 8 Lean witnesses, and 4 synthesis docs; wired 100% into Rati.lean (0 unreached).
