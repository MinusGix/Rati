# Bargaining, Game Theory & Mechanism Design (`bargaining`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `foundational` · **Core:** 38 files (37,618 L, avg 990 L/file) · **Sprawl:** 0 files (cap 0)

**Summary:** R-free axiomatic bargaining (Nash, Kalai-Smorodinsky, ROSE); Shapley/Harsanyi dividends <=> CoCo; N-player ROSE & MixedROSE; exact Payoff Dominance & Non-Productive proportionality boundaries; SuffixROSE & Kingmaker alpha-core obstruction; n=3 timing breakdown; ImpreciseROSE; extensive-form ContactTime, TwoSidedCarried, MixedIESDS, ProvenanceBond; full 6-jump NTU-to-TU perimeter; CarvingInvariance & HierarchicalROSE; splitting vs teaming asymmetry with memory, world-marks, gladness, and geometric NTU bargaining; CartesianBridge; VCG, Myerson, Arrow, Green-Laffont, Gibbard-Satterthwaite, discrete Myerson-Satterthwaite.

**Main gaps:** Endogenous derivation of players/lineages from physical dynamics (knowing WHEN game-theoretic framing is valid vs breaks); positive n >= 3 timing-stable / alpha-core-compatible rules; bargaining over incomplete/non-scalar human values and between bounded logical-inductor agents; continuous-type Myerson-Satterthwaite & alternating-offer Bayesian bargaining.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Bargaining, Game Theory & Mechanism Design"]
    A0["● solid: Axiomatic, strategic ROSE, NTU-to-TU & mechanism design"]
    P --> A0
    A1["○ understudied: Endogenous player boundaries & validity limits of game theory"]
    P --> A1
    A2["◐ thin: Bargaining between logical inductors & incomplete-value agents"]
    P --> A2
    B0["Pattern Physics, Spatial Worlds & Embodied Control (none)"]
    P -.-> B0
    B1["Human Values, Representation & Alignment (partial)"]
    P --> B1
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Endogenous player boundaries & validity limits of game theory** (`endogenous-validity`) | `○ understudied` | **P1** | Negative obstructions on carving/cloning/splitting (CarvingInvariance, HierarchicalROSE, Splitting, NoPayments) and CartesianBridge. | Players/lineages (Fin n) are still stipulated rather than derived from Patterns/Physics dynamics; no unified theorem stating when physical isolation justifies game-theoretic framing vs when boundaries dissolve. |
| **Bargaining between logical inductors & incomplete-value agents** (`bounded-and-incomplete-agents`) | `◐ thin` | **P1** | InfraLIDT -> CoCo, 2-player scalar NormativeBargaining, and comprehensive 2-player & N-player incomplete-cone, agent-relative, and Bid-Ask Logical-Inductor bargaining (Values/IncompleteBargaining, Values/ConeROSE, Values/DynamicConeBargaining, Values/NConeROSE, Values/AgentRelativeCones, Values/MixedConeCoalitions, Values/BoundedReflectiveValues: carving-invariant joint cone Pareto, Cautious vs Undominated IR, Cone-KS vs Cone-Nash vs Cone-ROSE separation under cone proliferation & k-amplified shark extortion, Cone NTU pre-contact supportability & weapon resistance, foreign-value pollution & coalition floors, Schelling clarification-punishment separation, concept-split bargaining unlock, Round-1 elicitation traps vs epsilon-slack, N-player multi-shark/proliferation immunity, n >= 3 boundary degeneracy & compatible-cloning polarity flip vs Cone-Nash, unified (-infty, 1) empathy/spite separation, N-player recursive ex-ante vs ex-post credal & Suffix-Protected Cone-ROSE, n = 2 vs n = 3 universal alpha-core dichotomy & foreign-coalition blocking, n = 2 vs n = 3 incomplete-cone timing, mixed-strategy NPlayerConeGame with correlated-mixture threat-resistance & 0 < 5 < 10 hedging hierarchy, finite-time spread-Lipschitz Bid-Ask ROSE & exact sharp 3/2 unilateral bounded-compute cap, bidAsk_provability_straddle convergence, and strategic/causal breakdown of value-belief rotation). | No alternating-offer incomplete Bayesian bargaining and no bargaining under partially shared / asymmetric ontologies with intra-fiber extraction or ProvenanceBond logical inductors. |
| **Axiomatic, strategic ROSE, NTU-to-TU & mechanism design** (`axiomatic-and-extensive`) | `● solid` | **P2** | Nash, KS, Shapley/CoCo, ROSE/MixedROSE/SuffixROSE/ImpreciseROSE, ContactTime/ExtensiveContact/TwoSidedCarried/MixedIESDS/ProvenanceBond, 6-jump NTU-to-TU, Splitting/History/Worlds/NoPayments, VCG/Myerson/Arrow/Green-Laffont/Gibbard-Satterthwaite. | No positive n >= 3 timing-stable + alpha-core-compatible rule; Myerson-Satterthwaite only on a 6-point grid; no alternating-offer Bayesian bargaining. |

## 3. Cross-Pillar Bridges

- **↔ [`patterns-physics`](patterns-physics.md)** (`P1` · `none`) — Anchors: *(none)*
  - *Question:* When is game theory the right abstraction, and when do physical boundaries make players/lineages intrinsic vs. ambiguous?
  - *Next:* Connect Patterns/World + Physics/ControlDecomposition (interchange_of_erasing) to Bargaining (CarvingInvariance / HierarchicalROSE / Splitting / NTUContact) to derive endogenous player boundaries and unify the four failure regimes of game-theoretic framing.
- **↔ [`human-values`](human-values.md)** (`P1` · `partial`) — Anchors: [IncompleteBargaining.lean](../../../Rati/Values/IncompleteBargaining.lean), [ConeROSE.lean](../../../Rati/Values/ConeROSE.lean), [DynamicConeBargaining.lean](../../../Rati/Values/DynamicConeBargaining.lean), [NConeROSE.lean](../../../Rati/Values/NConeROSE.lean), [AgentRelativeCones.lean](../../../Rati/Values/AgentRelativeCones.lean), [MixedConeCoalitions.lean](../../../Rati/Values/MixedConeCoalitions.lean), [BoundedReflectiveValues.lean](../../../Rati/Values/BoundedReflectiveValues.lean), [ReflectiveExtrapolation.lean](../../../Rati/Values/ReflectiveExtrapolation.lean), [StochasticReflectiveEquilibria.lean](../../../Rati/Values/StochasticReflectiveEquilibria.lean), [AsymmetricSharedOntologies.lean](../../../Rati/Values/AsymmetricSharedOntologies.lean), [NormativeBargaining.lean](../../../Rati/Bridge/NormativeBargaining.lean), [AsymmetricAgency.lean](../../../Rati/Irrationality/AsymmetricAgency.lean), [Objections.lean](../../../Rati/Irrationality/Objections.lean), [SelfChange.lean](../../../Rati/Irrationality/SelfChange.lean)
  - *Question:* How do incomplete, reflective, and partially aligned human values combine across people or sub-values via bargaining — and how do extra ("foreign") values behave in a bargain?
  - *Next:* Extend the incomplete-cone, coalitional, mixed-strategy, agent-relative, and Bid-Ask Logical-Inductor bargaining suite to partially shared / asymmetric ontologies (intra-fiber extraction vs non-adversarial delegation certificates) and alternating-offer Bayesian bargaining.

## 4. Verified Headline Theorems

- [`shapleyVal_unique`](../../../Rati/Bargaining/Shapley.lean#L511) (`reach: broad`, `scope: general`) — Uniqueness of the Shapley value over arbitrary characteristic-zero fields via Harsanyi dividends.
- [`roseVal_singlePerturb_invariant_iff`](../../../Rati/Bargaining/NonProductive.lean#L601) (`reach: model`, `scope: finite`) — Exact iff characterization of non-productive side-actions ignored by N-player ROSE.
- [`ContactTime.supports_iff`](../../../Rati/Bargaining/ContactTime.lean#L513) (`reach: broad`, `scope: finite`) — Characterization of outcomes supportable by a secure contact-time-invariant late bargaining rule.
- [`no_anonymous_pareto_cloneProof`](../../../Rati/Bargaining/CarvingInvariance.lean#L128) (`reach: broad`, `scope: finite`) — No anonymous Pareto-efficient bargaining rule is invariant to cloning.
- [`Splitting.factory_error`](../../../Rati/Bargaining/Splitting.lean#L181) (`reach: example`, `scope: finite`) — Every memoryless efficient secure harmony-respecting rule rewards splitting in the factory game.
- [`History.add_memory`](../../../Rati/Bargaining/History.lean#L286) (`reach: broad`, `scope: finite`) — Remembering original merged parties lifts any sound TU rule to a split-proof rule.
- [`NoPayments.split_pays_without_payments`](../../../Rati/Bargaining/NoPayments.lean#L138) (`reach: model`, `scope: finite`) — Without side payments, splitting still pays even with memory whenever halves keep refusal rights.
- [`NTUContact.ntu_pureMerlin_unsupportable`](../../../Rati/Bargaining/NTUContact.lean#L351) (`reach: example`, `scope: finite`) — Pure-benefactor NTU wall where derived-disagreement Nash fails to fund unilateral surplus creation.
- [`arrow_impossibility`](../../../Rati/Bargaining/MechanismDesign.lean#L803) (`reach: broad`, `scope: finite`) — Geanakoplos pivotal-voter proof of Arrow's impossibility over arbitrary finite electorates and >= 3 options.
- [`green_laffont_impossibility`](../../../Rati/Bargaining/MechanismDesign.lean#L454) (`reach: broad`, `scope: general`) — Combinatorial Green-Laffont impossibility over arbitrary ordered fields, contrasted with modal transparency.

## 5. Relevant Frontiers

- **`p1-human-values`** (`P1` · `open` · owner: unassigned) — Human values: partial alignment, incomplete preferences & reflection
  - *Done when:* General polymorphic Lean theorems (scope: general/finite, reach: broad/model) across three tracks: (1) partial-alignment robustness against near misses, indifferent harm, multi-step leaks, and extra foreign values beyond log-scalar utilities; (2) incomplete/partial-preorder decision & bargaining theory without forced scalarization; (3) open-ended reflection & ontology-splitting value stability bridged into at least two other pillars.
  - *Anti-goals:* Do not reduce human values to 2-state numerical toys or assume fixed scalar utilities everywhere without studying where scalarization fails.
- **`p1-when-game-theory-applies`** (`P1` · `open` · owner: unassigned) — Endogenous boundaries & the validity limits of game theory
  - *Done when:* General theorems deriving player boundaries/lineages from Patterns/Physics dynamics into Bargaining (Splitting / CarvingInvariance / HierarchicalROSE / NTUContact), unifying the validity/failure regimes, and extending bargaining to bounded logical-inductor and incomplete-value agents.
  - *Anti-goals:* Do not assume fixed player sets Fin n when the core question is how parties emerge or split.
