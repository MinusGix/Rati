# Logical Induction, Online Calibration & Infra-RL (`logical-induction`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `foundational` · **Core:** 132 files (80,354 L, avg 609 L/file) · **Sprawl:** 0 files (cap 0)

**Summary:** Complete R-free Garrabrant et al. logical induction over arbitrary ordered fields (Q); Sperner/Brouwer/Kakutani/GND existence; executable log-free MWU & Blackwell market makers; 1D defensive forecasting, bandits, performative multicalibration & omniprediction; Bid-Ask Infra-LI, Infra-Stochastic games, Q-exact CFR & Infra-CFR; Cesaro Aumann CE; Doob upcrossings & Q-exact logarithmic Solomonoff; predictor-trader co-training & prior wrappers; ideal-inductor dichotomy, forced market filters & unanswerable-question disagreement thresholds; adaptive policy existence & separation, polymorphic compactness, universal schedule characterization, clocked poly-time traders, exact Q Infra-minimax, and early concept-to-market bridges.

**Main gaps:** Dynamic concept/feature discovery replacing pre-fixed [Fintype i] critic lists; computable multi-claim coherent markets (DefensiveLI is 1D only); dramatic SLT integration (empirical free energy, phase transitions, non-asymptotic complexity geometry); stitching adaptive episodic Infra-RL concentration.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Logical Induction, Online Calibration & Infra-RL"]
    A0["● solid: Core axioms, existence, adaptive & universal criteria"]
    P --> A0
    A1["● solid: Executable online markets, omniprediction & Infra-RL"]
    P --> A1
    A2["◐ thin: Concept formation & feature discovery for LI efficiency"]
    P --> A2
    A3["◐ thin: Singular learning geometry inside logical induction"]
    P --> A3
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
| **Concept formation & feature discovery for LI efficiency** (`concept-efficiency`) | `◐ thin` | **P1** | Clocked poly-time ForecastCriterion/ForecastRouting, finite partition ConceptInductor/ConceptTraining, LemmaReuse, RestrictedContextMarket, and deterministic-Gibbs RatiSLT/InductionConcept. | Still operates on pre-fixed finite partitions/tables rather than discovering compressed ExpressibleFeatures dynamically; no general exploitation-vs-compression trade-off linking Condensation/SLT slow modes to trader bases. |
| **Singular learning geometry inside logical induction** (`slt-complexity`) | `◐ thin` | **P1** | Population Gibbs capital duality, empirical risk and settlement, and a complete imprecise disclosure test for arbitrary finite portfolios. Review frequency moves both thresholds in the sublevel ideals. | Link disclosure budgets to UniversalPrior mixtures and account for predictive uncertainty about the eventual payout. |
| **Core axioms, existence, adaptive & universal criteria** (`core-and-existence`) | `● solid` | **P2** | Full R-free Garrabrant et al. suite, Sperner/Brouwer/Kakutani existence, ideal-inductor dichotomy, forced market filters, unanswerable gap threshold, adaptive policy existence/separation, polymorphic compactness, universal schedule iff. | Existence relies on noncomputable Classical.choose + FiniteProjectionStream; computable multi-claim coherent markets remain open. |
| **Executable online markets, omniprediction & Infra-RL** (`online-and-infra`) | `● solid` | **P2** | Log-free MWU, Blackwell approachability, 1D defensive/performative multicalibration, Bid-Ask Infra-LI, Q-exact CFR/InfraCFR, Cesaro Aumann CE, Q-exact log-Solomonoff, co-training & prior wrappers, ExactInfra. | Computable DefensiveLI is 1D only; online/omniprediction bounds fix [Fintype i]; EpisodicInfraRL tabular Chebyshev and adaptive regret halves are not yet stitched. |

## 3. Cross-Pillar Bridges

- **↔ [`slt`](slt.md)** (`P1` · `partial`) — Anchors: [InductionEvidence.lean](../../../RatiSLT/InductionEvidence.lean), [InductionThreshold.lean](../../../RatiSLT/InductionThreshold.lean), [Sublevel.lean](../../../RatiSLT/Sublevel.lean), [SublevelMarket.lean](../../../RatiSLT/SublevelMarket.lean), [Observable.lean](../../../RatiSLT/Phase/Observable.lean), [PooledMarket.lean](../../../RatiSLT/Phase/PooledMarket.lean), [Windows.lean](../../../RatiSLT/Disclosure/Windows.lean), [Schedule.lean](../../../RatiSLT/Disclosure/Schedule.lean), [Critical.lean](../../../RatiSLT/Disclosure/Critical.lean), [Dominance.lean](../../../RatiSLT/Phase/Dominance.lean), [VertexMarket.lean](../../../RatiSLT/Analytic/VertexMarket.lean), [Power.lean](../../../RatiSLT/Analytic/Power.lean), [Critical.lean](../../../RatiSLT/Analytic/Critical.lean), [InfraLI.lean](../../../Rati/LogicalInduction/InfraLI.lean), [Settlement.lean](../../../RatiSLT/Phase/Settlement.lean), [Exchangeability.lean](../../../RatiSLT/Phase/Exchangeability.lean), [Pathwise.lean](../../../RatiSLT/Phase/Pathwise.lean), [Risk.lean](../../../RatiSLT/Analytic/Risk.lean), [Recurrence.lean](../../../RatiSLT/Analytic/Recurrence.lean), [EmpiricalMarket.lean](../../../RatiSLTExamples/EmpiricalMarket.lean)
  - *Question:* How do singular learning geometry (RLCT, Watanabe free energy, phase transitions, multiplier ideals / tropicalization) reshape Logical Induction, universal priors, and belief formation?
  - *Next:* Empirical free energies now drive an almost sure criterion for unrestricted disclosure portfolios with spreads and arbitrary maturity dates. Review density shifts local ideals even at the square-root boundary for conflicting references. Above it each visible reference imposes its own test and its share defeats every delay. At and below it the full posterior selects the global best stratum, whose shares defeat every delay. Smooth cooling above it on a line classifies delay feasibility even for interior references. InfraLI preserves safety under widening. Extend to universal prior mixtures and uncertain final payouts.
- **↔ [`condensation`](condensation.md)** (`P1` · `partial`) — Anchors: [CommonKnowledge.lean](../../../Rati/Condensation/CommonKnowledge.lean), [ConceptMarket.lean](../../../Rati/Condensation/ConceptMarket.lean), [ConceptTransfer.lean](../../../Rati/Condensation/ConceptTransfer.lean), [ContextLearning.lean](../../../Rati/Condensation/ContextLearning.lean), [ConceptInductor.lean](../../../Rati/Bridge/ConceptInductor.lean), [LemmaReuse.lean](../../../Rati/Bridge/LemmaReuse.lean)
  - *Question:* How does concept formation / condensation make Logical Induction computationally efficient by discovering compact reusable ExpressibleFeatures?
  - *Next:* Push beyond finite partition tables in ConceptTransfer/ContextLearning to connect Condensation (Approximate / Transfer / LearnablePart / spectral slow modes) directly into LogicalInduction (Features / BudgetedOnline / Omniprediction / CoTrainedLIA) with provable exploitation-vs-compression bounds.
- **↔ [`human-values`](human-values.md)** (`P1` · `partial`) — Anchors: [EpistemicCalibration.lean](../../../Rati/Bridge/EpistemicCalibration.lean), [IrrationalityInfra.lean](../../../Rati/Bridge/IrrationalityInfra.lean)
  - *Question:* How should an embedded agent reason under logical and normative uncertainty about incomplete, reflective human values and near-miss alignment?
  - *Next:* Connect ValueExtension, Reflection, OriginalJudge, and SoftEdges with LogicalInduction (InfraLI, PerformativeOmniprediction, GapThreshold) to analyze persistent normative disagreement and value-reflective markets.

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

## 5. Relevant Frontiers

- **`p1-human-values`** (`P1` · `open` · owner: unassigned) — Human values: partial alignment, incomplete preferences & reflection
  - *Done when:* General polymorphic Lean theorems (scope: general/finite, reach: broad/model) across three tracks: (1) partial-alignment robustness against near misses, indifferent harm, multi-step leaks, and extra foreign values beyond log-scalar utilities; (2) incomplete/partial-preorder decision & bargaining theory without forced scalarization; (3) open-ended reflection & ontology-splitting value stability bridged into at least two other pillars.
  - *Anti-goals:* Do not reduce human values to 2-state numerical toys or assume fixed scalar utilities everywhere without studying where scalarization fails.
- **`p1-slt-for-theory`** (`P1` · `open` · owner: unassigned) — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT
  - *Done when:* Track A is proved for finite competition, posterior readers, agreement of cost rates across visible references, singular value/bias confounding with successive decision switches, incomplete-preference decisions from shared reports, empirical settlement thresholds under explicit tail conditions, anytime error bounds, adaptive Gaussian WBIC corrections, exact reciprocal-temperature calibration through multiplicity, joint fluctuations of measured crossing locations, posterior prediction from three free energies, complete recurrent mixtures and weak limits at critical cooling for arbitrary reference geometries, class-wise stability of posterior reports, recurrent mixture laws for collinear references above the square-root window, exact adaptive control of attainable log odds at the RLCT and multiplicity scales, and abrupt reversals. For fixed unequal-loss pairs all regular crossings on the entire temperature axis correspond in order, and the large-prior threshold has an expansion through the amplitude. Fixed simple roots have a joint Gaussian limit, and large-prior switches separate reference and singular fluctuations. The full phase law carries to expectations at second moments on compact temperature intervals. Fixed priors can prescribe arbitrary finite crossing patterns while keeping exponents, amplitudes and first stochastic corrections unchanged. The switch distances and counts at nondegenerate contacts of every order are classified, including the joint count patterns on opposing normal crossings. The adaptive WBIC expansion reaches vanishing error and characterizes calibration at constant resolution. Deterministic order-one differences in WBIC and order-beta differences from the fitted log odds have a necessary and sufficient two-kernel test. The common Gaussian field gives the full joint law of quadratic comparisons and calibrations. The semidefinite order characterizes almost sure direction at the third crossing scale. Sufficient observation maps show how sharing or separating the data changes the stochastic winner even at identical population profiles. Both endpoints of total variation for detecting empirical selection are exact through the first two nonzero orders. The full critical experiment with a common support is determined, including strict comparison of finite budgets. A single expectation per basin predicts the empirical switch, and three reusable queries recover the pole data and calibrated stochastic response. Rare new symbols and ordinary fluctuations have a joint critical experiment with exact identification, finite disclosure limits and uniform inverse widths for novel reports. Partially shared marks give exact Poisson and Gaussian width curves. At the second threshold the limiting experiment identifies all rare rates and separates states within classes by Gaussian shifts. The positive-temperature joint law includes the global correction, coupled local integrals on surviving faces, nested transition windows and recurrence of every point of the weak support. Selection margins for bounded schedules and hidden observation thresholds include uncalibrated reference fluctuations, ratios of arbitrary pools and moving log priors. NormalCrossing, PhaseTransition, ValueBias, ValueLearning, EmpiricalMarket, SignalParity and Reentry give unconditional witnesses, including a sharp Gaussian correction variance dichotomy at fixed singularity type. The two tracks meet through hard sublevel formulas for posterior competition and Gaussian cancellation. Track B now has sublevel budgets at every finite resolution and a weighted ideal criterion for empirical disclosure, including a common event for all families below the square-root calendar and uniformity over all schedules for fixed costs at equality. Above it all-vertex families admit an exact test per reference and every visible distribution returns on intervals of arbitrary relative length. Arbitrary portfolios are classified for dated disclosures, with exact density shifts of the ideal test and a guarantee under InfraLI widening. Extend to universal priors and unknown terminal outcomes.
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
