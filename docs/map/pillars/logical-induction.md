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

- **↔ [`slt`](slt.md)** (`P1` · `partial`) — Anchors: [InductionEvidence.lean](../../../RatiSLT/InductionEvidence.lean), [InductionThreshold.lean](../../../RatiSLT/InductionThreshold.lean), [InductionScore.lean](../../../RatiSLT/InductionScore.lean), [UniversalPrior.lean](../../../Rati/LogicalInduction/UniversalPrior.lean), [SingularPrior.lean](../../../RatiSLTExamples/SingularPrior.lean), [Sequential.lean](../../../RatiSLT/Phase/Sequential.lean), [Universal.lean](../../../RatiSLT/Analytic/Universal.lean), [Sublevel.lean](../../../RatiSLT/Sublevel.lean), [SublevelMarket.lean](../../../RatiSLT/SublevelMarket.lean), [Observable.lean](../../../RatiSLT/Phase/Observable.lean), [PooledMarket.lean](../../../RatiSLT/Phase/PooledMarket.lean), [Windows.lean](../../../RatiSLT/Disclosure/Windows.lean), [Schedule.lean](../../../RatiSLT/Disclosure/Schedule.lean), [Critical.lean](../../../RatiSLT/Disclosure/Critical.lean), [Dominance.lean](../../../RatiSLT/Phase/Dominance.lean), [VertexMarket.lean](../../../RatiSLT/Analytic/VertexMarket.lean), [Power.lean](../../../RatiSLT/Analytic/Power.lean), [Critical.lean](../../../RatiSLT/Analytic/Critical.lean), [InfraLI.lean](../../../Rati/LogicalInduction/InfraLI.lean), [Settlement.lean](../../../RatiSLT/Phase/Settlement.lean), [Exchangeability.lean](../../../RatiSLT/Phase/Exchangeability.lean), [Pathwise.lean](../../../RatiSLT/Phase/Pathwise.lean), [Risk.lean](../../../RatiSLT/Analytic/Risk.lean), [Recurrence.lean](../../../RatiSLT/Analytic/Recurrence.lean), [EmpiricalMarket.lean](../../../RatiSLTExamples/EmpiricalMarket.lean)
  - *Question:* How do singular learning geometry (RLCT, Watanabe free energy, phase transitions, multiplier ideals / tropicalization) reshape Logical Induction, universal priors, and belief formation?
  - *Next:* Empirical free energies now drive an almost sure criterion for unrestricted disclosure portfolios with spreads and arbitrary maturity dates. Review density shifts local ideals even at the square-root boundary for conflicting references. Above it each visible reference imposes its own test and its share defeats every delay. At and below it the full posterior selects the global best stratum, whose shares defeat every delay. Smooth cooling above it on a line classifies delay feasibility even for interior references. InfraLI preserves safety under widening. Countable portfolios now give simultaneous anytime log-score barriers and selection or escape in empirical singular catalogues. Rational UniversalPrior truncations integrate analytic crossing likelihoods exactly. Absolute uniform convergence can coexist with arbitrarily slow divergent log loss. With a common log-loss bound the same separation holds for cumulative conditional risk. Within a basin, the exact Wat09 conditional error now has an almost sure coefficient and a full mean expansion with no uniform log-loss bound. Characterize uncertain final payouts and forecasts across incompatible references.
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
  - *Done when:* Track A now covers finite competing empirical basins, Gaussian selection with incompatible references, joint residual and expectation laws, and fixed and adaptive temperature diagrams. The finite-variance iterated-logarithm law gives the exact joint set of recurrent reference excursions and the earliest random limiting mixtures. Common minimizing faces classify mixtures reachable under subleading charges. At third moments explicit RLCT and multiplicity cutoffs decide permanent concentration, with every posterior share recurring at equality despite concentration in probability. Convex hull distance sets the group cutoff. At the group cutoff every mass recurs exactly when some first rival meets a nearest face of rank at most four. Normalized singular families realize both sides with matching individual free energy processes against the outsider. Conditional report counts shift the group threshold by an exact information-dependent factor with Poisson and Gaussian testing curves at recurrent mixtures. For collinear references the full recurrent posterior mixtures follow from a closed strip or segment of tilts, including all boundary displacements. Normal crossings realize value and bias confounding, successive decisions, recurring market changes and two independently prescribable reversal cutoffs within one posterior. Regular crossings, higher contacts and tuned sample-size sweeps have joint location and count laws. Shared recovery times follow from first and permanent crossings. One critical reader suffices for recurrent reversals of a common label across arbitrarily dependent streams. Joint WBIC fluctuations, reference-free estimation and almost-sure recovery on general observation spaces connect the theory to posterior measurements. Hidden reports have exact information thresholds, Gaussian and rare-symbol experiments and a hierarchy of common partitions. All logarithmic coefficients at the leading pole transfer to empirical decisions. An intrinsic Newton polygon bounds the number and orders of switching scales. Normalized examples attain the joint multiplicity and Taylor-degree bounds for any finite list of increasing positive rational scales. Two-term faces have exact switch probabilities, localization and asymptotic uniqueness. Track B gives sublevel budgets at every finite resolution, Blackwell separation tests and weighted ideals for empirical disclosure. Dated portfolios admit exact criteria with review-density shifts, including conflicting references through the square-root scale, vertex families above it and guarantees under InfraLI widening. The tracks meet in sublevel formulas for competition and cancellation. Countable empirical mixtures have anytime bounds and pathwise escape rates without uniform local expansions. Exact rational UniversalPrior truncations can share the same positive coefficient while their growing mixture has arbitrarily slow divergent cost. A common loss bound transfers these rates to cumulative conditional error, with Hellinger bounds beyond this regime. Resolution gives the cumulative Wat09 prediction law at two moments, even under slow predictable changes of power. Extend to incompatible predictive references, unknown terminal outcomes, interior reference charges and finer analytic jumping loci.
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
