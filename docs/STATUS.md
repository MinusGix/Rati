# Rati Research Radar (`docs/STATUS.md`)

> **Level-0 Overview** (auto-generated from [research.map](map/research.map) via `python3 docs/map/build.py`).
> Click any pillar below to drill into its **Level-1 subgraph** (`docs/map/pillars/<id>.md`), or open the [Interactive Aligned-Agent Chart](map/index.html) · [Multi-Agent Charter](../AGENTS.md).

## 1. Health At A Glance

- **Lean:** **828 core** (243,398 L) · **255 sprawl** (23.5%) · **`0` sorries** · **`0`** unreached from `Rati.lean` · **`7/44`** direct `vendor/slt` importers (`vendor/slt`: 317 files)
- **Coverage across 29 sub-areas:** `◌ unexplored`: **6** · `○ understudied`: **4** · `◐ thin`: **9** · `● solid`: **10**
- **Docs (`docs/*.md`):** 61 core · 4 `LOGICAL_*` · 1 `CONDENSATION_*` · 0 `SLT_*` · 0 `PARITY_*` · **Verified claims:** 96

## 2. Understudied & Blind-Spot Radar (Start Here)

Sorted by largest knowledge gap (`unexplored` → `understudied` → `thin`, `P1` first):

| Coverage | Pri | Sub-Area (Drill Down) | Biggest Gap |
|---|---|---|---|
| `◌ unexplored` | **P1** | [`bargaining`](map/pillars/bargaining.md) / **Bargaining between logical inductors & incomplete-value agents** | No bargaining between bounded/performative logical inductors (ROSE/NTUContact/ProvenanceBond) and no bargaining over incomplete... |
| `◌ unexplored` | **P1** | [`condensation`](map/pillars/condensation.md) / **Continuous / noisy Natural Abstractions & dynamical emergence** | No continuous / Gaussian / redundant-sensor Natural Abstractions theory (Wentworth), no dynamical condensation driven by SLT ph... |
| `◌ unexplored` | **P1** | [`cybernetics`](map/pillars/cybernetics.md) / **Requisite Variety, Good Regulator & feedback homeostasis** | Zero formalization of Ashby's Law of Requisite Variety (exact & noisy/MI), Conant-Ashby Good Regulator (+ sharp failure modes u... |
| `◌ unexplored` | **P1** | [`patterns-physics`](map/pillars/patterns-physics.md) / **Noise-tolerant approximate boundaries & continuous physics** | Zero probabilistic/noisy operational factorization |
| `◌ unexplored` | **P1** | [`slt`](map/pillars/slt.md) / **Competing-singularity phase transitions (concepts & values)** | Core Track A target: formalize competing local singularities (W_i, lambda_i, L_i) with F_n(W_i) ~ n L_i + lambda_i log n drivin... |
| `◌ unexplored` | **P1** | [`slt`](map/pillars/slt.md) / **Non-asymptotic / structural SLT (multiplier ideals & tropicalization)** | Core Track B target: formulate RLCT / jumping numbers via multiplier ideals, sublevel filtrations U_eps = {K < eps} as pro-obje... |
| `○ understudied` | **P1** | [`bargaining`](map/pillars/bargaining.md) / **Endogenous player boundaries & validity limits of game theory** | Players/lineages (Fin n) are still stipulated rather than derived from Patterns/Physics dynamics |
| `○ understudied` | **P1** | [`cybernetics`](map/pillars/cybernetics.md) / **Physical self-modification & hardware vulnerability** | Embedded.code_fixed keeps agent code immutable |
| `○ understudied` | **P1** | [`logical-induction`](map/pillars/logical-induction.md) / **Singular learning geometry inside logical induction** | No stochastic empirical free energy, no competing-singularity belief phase transitions inside UniversalPrior/InfraLI, and no no... |
| `○ understudied` | **P2** | [`cartesian-counterfactual`](map/pillars/cartesian-counterfactual.md) / **Wire-graph counterfactuals <-> Modal / LI / NullSites** | Zero formal connection to Modal provability, LogicalInduction/ChoiceSite, or Math/NullSites wobble-site limits despite studying... |
| `◐ thin` | **P1** | [`human-values`](map/pillars/human-values.md) / **Incomplete & incommensurable preferences** | Needs extension from single-agent cones to agent-relative/interpersonal valuation and incomplete-preference bargaining. |
| `◐ thin` | **P1** | [`human-values`](map/pillars/human-values.md) / **Multi-person aggregation & asymmetric agency** | Mostly 2-player scalar utilities |
| `◐ thin` | **P1** | [`human-values`](map/pillars/human-values.md) / **Partial alignment, near-miss tolerance & extra ("foreign") values** | Lacks general conditions making near misses and extra/unshared values safe beyond log-product scalar utility — especially unmod... |
| `◐ thin` | **P1** | [`human-values`](map/pillars/human-values.md) / **Open-ended reflection & legitimate value change** | Reflection models still assume either contraction to a fixed point or a preset anchor |
| `◐ thin` | **P1** | [`human-values`](map/pillars/human-values.md) / **Value ontology & concept splitting** | Needs dynamic ontology splitting under Bayesian/SLT phase transitions, approximate Condensation.Transfer regret bounds for inco... |
| `◐ thin` | **P1** | [`logical-induction`](map/pillars/logical-induction.md) / **Concept formation & feature discovery for LI efficiency** | Still operates on pre-fixed finite partitions/tables rather than discovering compressed ExpressibleFeatures dynamically |
| `◐ thin` | **P1** | [`patterns-physics`](map/pillars/patterns-physics.md) / **Spatial local worlds & exact operational factorization** | The two halves are completely disconnected |
| `◐ thin` | **P1** | [`slt`](map/pillars/slt.md) / **Blackwell, batching & deterministic Gibbs <-> LI bridge** | Induction* uses deterministic population Gibbs weights rather than stochastic empirical free energy |
| `◐ thin` | **P2** | [`math-shared`](map/pillars/math-shared.md) / **Probability-zero conditioning & pointfree / localic probability** | No localic/sublocale valuation bridge (LocaleLean) uniting Simpson randomness sublocales with Walley/Infra-Bayesian lower previ... |

## 3. Pillar Directory (Click for Subgraph)

| Pillar | Pri | Core / Sprawl | Sub-Area Coverage | Primary Frontier Gap |
|---|---|---:|---|---|
| [**Human Values, Representation & Alignment**](map/pillars/human-values.md) (`human-values`) | **P1** | 61 / 0 | ● 2 · ◐ 5 | General partial-alignment theorems beyond 1-step/log-scalar models (indifferent harm, multi-... |
| [**Logical Induction, Online Calibration & Infra-RL**](map/pillars/logical-induction.md) (`logical-induction`) | **P1** | 132 / 0/0 | ● 2 · ◐ 1 · ○ 1 | Dynamic concept/feature discovery replacing pre-fixed [Fintype i] critic lists |
| [**Singular Learning Theory**](map/pillars/slt.md) (`slt`) | **P1** | 38 / 11/11 | ● 1 · ◐ 1 · ◌ 2 | Competing-singularity Bayesian phase transitions driving dynamical concept/belief/value shif... |
| [**Condensation & Shared Concepts**](map/pillars/condensation.md) (`condensation`) | **P1** | 410 / 0/0 | ● 1 · ◌ 1 | Breaking out of finite discrete lookup tables + Classical.choose |
| [**Bargaining, Game Theory & Mechanism Design**](map/pillars/bargaining.md) (`bargaining`) | **P1** | 38 / 0/0 | ● 1 · ○ 1 · ◌ 1 | Endogenous derivation of players/lineages from physical dynamics (knowing WHEN game-theoreti... |
| [**Pattern Physics, Spatial Worlds & Embodied Control**](map/pillars/patterns-physics.md) (`patterns-physics`) | **P1** | 71 / 146/146 | ◐ 1 · ◌ 1 | Unifying Rati/Patterns with Physics/Control and Cartesian/Structure |
| [**Cybernetics, Feedback & Embedded Self-Modification**](map/pillars/cybernetics.md) (`cybernetics`) | **P1** | 12 / 0/0 | ○ 1 · ◌ 1 | A dedicated formal Cybernetics core: Ashby's Law of Requisite Variety (exact & information-t... |
| [**Cartesian Frames & Counterfactuals**](map/pillars/cartesian-counterfactual.md) (`cartesian-counterfactual`) | **P1** | 21 / 0/0 | ● 1 · ○ 1 | Infinite/Polish-space Kosoy infra-measures |
| [**Modal Logic, Provability & Bounded Lob**](map/pillars/modal.md) (`modal`) | **P2** | 24 / 0/0 | ● 1 | Arithmetical self-reference derived from PA/Godel numbering/Kleene recursion (DiagForm bakes... |
| [**Statistical Learning Foundations**](map/pillars/learning.md) (`learning`) | **P2** | 8 / 87/87 | ● 1 | Consolidating the remaining 87 small transitive helper files (deficiency, empirical frequenc... |
| [**Shared Pure-Math & Probability-Zero Foundations**](map/pillars/math-shared.md) (`math-shared`) | **P2** | 13 / 11/11 | ◐ 1 | Pointfree/localic probability bridge (LocaleLean + NullSites/NullMixture + Infra-Bayesian lo... |

## 4. Cross-Pillar Bridges

| Bridge | Pri | Status | Anchors | Next Generalizing Step |
|---|---|---|---:|---|
| [`slt`](map/pillars/slt.md) ↔ [`logical-induction`](map/pillars/logical-induction.md) | **P1** | `partial` | 4 | Extend deterministic Gibbs Induction* in two directions: (A) stochastic empirical SLT.FreeEnergy & competing-singularity b... |
| [`condensation`](map/pillars/condensation.md) ↔ [`logical-induction`](map/pillars/logical-induction.md) | **P1** | `partial` | 6 | Push beyond finite partition tables in ConceptTransfer/ContextLearning to connect Condensation (Approximate / Transfer / L... |
| [`slt`](map/pillars/slt.md) ↔ [`condensation`](map/pillars/condensation.md) | **P1** | `stub` | 2 | Formalize competing singular basins (W_1, lambda_1, L_1) vs (W_2, lambda_2, L_2) under SLT.FreeEnergy and characterize whe... |
| [`patterns-physics`](map/pillars/patterns-physics.md) ↔ [`bargaining`](map/pillars/bargaining.md) | **P1** | `none` | 0 | Connect Patterns/World + Physics/ControlDecomposition (interchange_of_erasing) to Bargaining (CarvingInvariance / Hierarch... |
| [`patterns-physics`](map/pillars/patterns-physics.md) ↔ [`cybernetics`](map/pillars/cybernetics.md) | **P1** | `stub` | 1 | Unify Patterns/World + Physics/ControlDecomposition + Cartesian/Structure (rectangular Chu frames), replace "one brain eve... |
| [`human-values`](map/pillars/human-values.md) ↔ [`bargaining`](map/pillars/bargaining.md) | **P1** | `partial` | 4 | Extend NormativeBargaining and Geometric/NoPayments beyond 2-player scalar utilities to incomplete preorders, foreign-valu... |
| [`human-values`](map/pillars/human-values.md) ↔ [`condensation`](map/pillars/condensation.md) | **P1** | `partial` | 1 | Extend OntologySplitting (CommonPart & LearnablePart value-faithfulness, refinement cone-shrinking, crack lower bounds) to... |
| [`human-values`](map/pillars/human-values.md) ↔ [`slt`](map/pillars/slt.md) | **P1** | `none` | 0 | Build genuine singular parameter spaces of (theta, psi) value/bias models using vendor/slt (FreeEnergy & BayesGibbs), anal... |
| [`human-values`](map/pillars/human-values.md) ↔ [`logical-induction`](map/pillars/logical-induction.md) | **P1** | `partial` | 2 | Connect ValueExtension, Reflection, OriginalJudge, and SoftEdges with LogicalInduction (InfraLI, PerformativeOmnipredictio... |
| [`human-values`](map/pillars/human-values.md) ↔ [`patterns-physics`](map/pillars/patterns-physics.md) | **P1** | `stub` | 2 | Connect Patterns (World / Tickets / Record / Hidden) and Ownership.Settles with PastValues, OriginalJudge, and ValueExtens... |
| [`modal`](map/pillars/modal.md) ↔ [`cartesian-counterfactual`](map/pillars/cartesian-counterfactual.md) | **P2** | `none` | 0 | Translate Modal/Decision, LogicalInduction/ChoiceSite, and Cartesian/Dilemmas into RelCloth and characterize where wire-cu... |
| [`slt`](map/pillars/slt.md) ↔ `ml-models` | **P2** | `none` | 0 | Parked until P1 theoretical bridges produce crisp empirical predictions. |

## 5. Active Frontiers

| Pri | Frontier | Status | Pillars | Core Goal |
|---|---|---|---|---|
| **P1** | `p1-human-values` — Human values: partial alignment, incomplete preferences & reflection | `open` | [`human-values`](map/pillars/human-values.md), [`bargaining`](map/pillars/bargaining.md), [`condensation`](map/pillars/condensation.md), [`logical-induction`](map/pillars/logical-induction.md) | How do we represent human values abstractly (incomplete/incommensurable preferences, open-ended reflection) AND desig... |
| **P1** | `p1-slt-for-theory` — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT | `open` | [`slt`](map/pillars/slt.md), [`logical-induction`](map/pillars/logical-induction.md), [`condensation`](map/pillars/condensation.md), [`human-values`](map/pillars/human-values.md) | How do both (A) competing-singularity Watanabe phase transitions and (B) non-asymptotic structural SLT (multiplier id... |
| **P1** | `p1-concepts-for-li` — Concept formation & condensation for Logical Induction efficiency | `open` | [`condensation`](map/pillars/condensation.md), [`logical-induction`](map/pillars/logical-induction.md) | How can a resource-bounded logical inductor form or condense shared abstractions to compress its feature/trader basis... |
| **P1** | `p1-embodied-physics-cybernetics` — Unified embodied physics, approximate boundaries & formal cybernetics | `open` | [`patterns-physics`](map/pillars/patterns-physics.md), [`cybernetics`](map/pillars/cybernetics.md), [`cartesian-counterfactual`](map/pillars/cartesian-counterfactual.md) | How do spatial locality, operational factorization, noise-tolerant approximate boundaries, feedback control/cyberneti... |
| **P1** | `p1-when-game-theory-applies` — Endogenous boundaries & the validity limits of game theory | `open` | [`bargaining`](map/pillars/bargaining.md), [`patterns-physics`](map/pillars/patterns-physics.md), [`logical-induction`](map/pillars/logical-induction.md), [`human-values`](map/pillars/human-values.md) | When is game-theoretic / bargaining analysis actually the right abstraction for embedded agents, and how do physical... |
| **P2** | `p2-lesswrong-frontiers` — Broader LessWrong / alignment formalizations | `open` | [`condensation`](map/pillars/condensation.md), [`human-values`](map/pillars/human-values.md), [`logical-induction`](map/pillars/logical-induction.md), [`patterns-physics`](map/pillars/patterns-physics.md) | Formalize major unaddressed alignment theories that reinforce P1 fronts: continuous Natural Abstractions, Selection T... |
| **P2** | `p2-empirical-ml` — Empirical ML & neural-network targets | `parked` | [`slt`](map/pillars/slt.md), [`condensation`](map/pillars/condensation.md), [`logical-induction`](map/pillars/logical-induction.md), [`human-values`](map/pillars/human-values.md) | Translate mature theoretical predictions from P1 fronts into sharp empirical experiments on real ML models. |

## 6. Shared Hidden Grounds & Remaining Pruning

- **Hidden grounds:** **`party`** (What counts as one party or agent?) · **`concept`** (What counts as a concept or feature?) · **`values`** (How are human values represented?) · **`baseline`** (Compared with what? (Default / zero / pre-contact)) · **`noise`** (Exact vs. approximate / noisy structure) · **`compute`** (Cost of thinking and representation) · **`chance`** (Probability zero and non-classical uncertainty) · **`record`** (Physical persistence of records and rules)
- **Open pruning targets:** `physics-audit-cleanup` (~146 files in [`patterns-physics`](map/pillars/patterns-physics.md))
