# Human Values, Representation & Alignment (`human-values`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `active` · **Core:** 59 files (31,313 L, avg 531 L/file) · **Sprawl:** 0 files

**Summary:** Abstract representation of human values, partial-alignment robustness against near misses & extra ("foreign") values, incomplete preferences, reflection & endorsement, bounded/irrational planners (6-slot Bellman algebra), quantilization, Kosoy anchoring, persuasion/compartmentalization, corrigibility, normative uncertainty, bounded-pull sharing, internal Fisher markets, original-judge invariance, and reason setoids.

**Main gaps:** General partial-alignment theorems beyond 1-step/log-scalar models (indifferent harm, multi-step drift, non-scalar/incomplete preferences); general incomplete-preference decision & bargaining theory; open-ended reflective processes without fixed target utilities; value-concept splitting under condensation/SLT.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Human Values, Representation & Alignment"]
    A0["● solid: Bounded-pull & geometric sharing"]
    P --> A0
    A1["● solid: Bounded / irrational planners & mild optimization"]
    P --> A1
    A2["◐ thin: Partial alignment, near-miss tolerance & extra ('foreign') values"]
    P --> A2
    A3["◐ thin: Incomplete & incommensurable preferences"]
    P --> A3
    A4["◐ thin: Open-ended reflection & legitimate value change"]
    P --> A4
    A5["○ understudied: Value ontology & concept splitting"]
    P --> A5
    A6["◐ thin: Multi-person aggregation & asymmetric agency"]
    P --> A6
    B0["Bargaining, Game Theory & Mechanism Design (partial)"]
    P --> B0
    B1["Condensation & Shared Concepts (none)"]
    P -.-> B1
    B2["Singular Learning Theory (none)"]
    P -.-> B2
    B3["Logical Induction, Online Calibration & Infra-RL (partial)"]
    P --> B3
    B4["Pattern Physics, Spatial Worlds & Embodied Control (stub)"]
    P -.-> B4
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Value ontology & concept splitting** (`value-ontology`) | `○ understudied` | **P1** | Fine-to-coarse fiber-spread regret and quantilizer protection against ontology cracks (OntologyAndDrift). | Zero connection to Condensation or SLT; completely open what happens to weights/shares when a learned concept splits in two or dissolves under refinement. |
| **Partial alignment, near-miss tolerance & extra ("foreign") values** (`partial-alignment`) | `◐ thin` | **P1** | 1-step hybrid soft-edge loss bounds, log-product containment of multiplicative Goodhart & wrong weights, distaste ceilings, leaky-conversation bounds, ownership commutation drift, correction basins (SoftEdges, WrongValues, Distaste, TwoLayers, Ownership, Objections, CorrectionBasin). | Lacks general conditions making near misses and extra/unshared values safe beyond log-product scalar utility — especially unmodeled indifferent harm ("careless"), multi-step compounding leaks across successors, foreign-value coalitions trading behind our back, and partial alignment over incomplete preferences. |
| **Incomplete & incommensurable preferences** (`incomplete-preferences`) | `◐ thin` | **P1** | Non-scalar choice/preorder/cone foundations over arbitrary ordered fields (Values/PreferenceFoundations: Sen alpha+beta, acyclicity, Plott path-independence, unresolved cones over mixtures & sweetening-resistant incomparability, exact belief-value rotation boundary, DecTree Bellman dynamic consistency, cyclic vs acyclic cone pumps, negative VOI, monotone revealed-cone commitment, foreign tie-break lock-in, history-lifting sufficiency), plus finite preference extension & world utility (ValueExtension, WorldUtility, HumanCare, HistoryOrder). | Needs extension from single-agent cones to agent-relative/interpersonal valuation, incomplete-preference bargaining, and value ontology / concept splitting under refinement. |
| **Open-ended reflection & legitimate value change** (`reflection-endorsement`) | `◐ thin` | **P1** | Contractive reflective hierarchies, Kosoy pre-interaction anchoring, natural-grounding restoring drift, reason-respecting setoids, original-judge coinduction (Reflection, ReflectiveHierarchy, EndorsedChange, Reasons, RestoringDrift, OriginalJudge). | Reflection models still assume either contraction to a fixed point or a preset anchor; lacks a clean theory of open-ended reflection, concept/ontology revision during reflection, and physical-record persistence of endorsement rules. |
| **Multi-person aggregation & asymmetric agency** (`multi-person`) | `◐ thin` | **P1** | Scale-invariant meta-aggregation (rangeNorm, minimax-regret, Nash/ROSE), 2-principal asymmetric-irrationality exploitation & biased majority cycles (NormativeUncertainty, NormativeBargaining, AsymmetricAgency, Objections). | Mostly 2-player scalar utilities; lacks general crowd aggregation for incomplete, changing, or partially aligned values. |
| **Bounded-pull & geometric sharing** (`bounded-pull-sharing`) | `● solid` | **P1** | Concave elasticity pull, soft-log geometric choice, Fisher internal markets, KL weight-loss bounds (Pull, GeometricChoice, InternalMarket, WrongValues). | Still assumes scalar differentiable goods and fixed party weights; needs extension to incomplete/non-scalar values and dynamic ontology splits. |
| **Bounded / irrational planners & mild optimization** (`irrational-planners`) | `● solid` | **P2** | 6-slot composable Bellman algebra, Chan-Critch-Dragan biases, R-free quantilization & Best-of-N caps, PBRS/STARC identifiability, (beta, delta) time inconsistency, corrigibility off-switch phase transition. | Mostly single-step or fixed-horizon MDPs; dynamic multi-step stealth-then-coup games and two-player biased-human CIRL remain unbuilt. |

## 3. Cross-Pillar Bridges

- **↔ [`bargaining`](bargaining.md)** (`P1` · `partial`) — Anchors: [NormativeBargaining.lean](../../../Rati/Bridge/NormativeBargaining.lean), [AsymmetricAgency.lean](../../../Rati/Irrationality/AsymmetricAgency.lean), [Objections.lean](../../../Rati/Irrationality/Objections.lean), [SelfChange.lean](../../../Rati/Irrationality/SelfChange.lean)
  - *Question:* How do incomplete, reflective, and partially aligned human values combine across people or sub-values via bargaining — and how do extra ("foreign") values behave in a bargain?
  - *Next:* Extend NormativeBargaining and Geometric/NoPayments beyond 2-player scalar utilities to incomplete preorders, foreign-value coalitions, ontology-splitting concerns, and dynamic reflective bargaining.
- **↔ [`condensation`](condensation.md)** (`P1` · `none`) — Anchors: *(none)*
  - *Question:* Which learned concepts preserve what humans actually value, and how do ontology cracks or concept splits distort partial alignment?
  - *Next:* Connect Irrationality/OntologyAndDrift and Bridge/WorldUtility with Condensation (Transfer / Approximate / LearnablePart) to characterize value-preserving abstractions and split-resistant value representations.
- **↔ [`slt`](slt.md)** (`P1` · `none`) — Anchors: *(none)*
  - *Question:* How do singular geometries and phase transitions affect reward identifiability, near-miss value generalization, and benign-vs-misaligned basin switches?
  - *Next:* Build genuine singular parameter spaces of (theta, psi) value/bias models using vendor/slt (FreeEnergy & BayesGibbs), analyzing phase transitions between benign, partially aligned, and deceptive value basins.
- **↔ [`logical-induction`](logical-induction.md)** (`P1` · `partial`) — Anchors: [EpistemicCalibration.lean](../../../Rati/Bridge/EpistemicCalibration.lean), [IrrationalityInfra.lean](../../../Rati/Bridge/IrrationalityInfra.lean)
  - *Question:* How should an embedded agent reason under logical and normative uncertainty about incomplete, reflective human values and near-miss alignment?
  - *Next:* Connect ValueExtension, Reflection, OriginalJudge, and SoftEdges with LogicalInduction (InfraLI, PerformativeOmniprediction, GapThreshold) to analyze persistent normative disagreement and value-reflective markets.
- **↔ [`patterns-physics`](patterns-physics.md)** (`P1` · `stub`) — Anchors: [Ownership.lean](../../../Rati/Irrationality/Ownership.lean), [WorldUtility.lean](../../../Rati/Bridge/WorldUtility.lean)
  - *Question:* How do human values, boundaries of ownership, and records of past endorsement attach to physical patterns and mutable hardware?
  - *Next:* Connect Patterns (World / Tickets / Record / Hidden) and Ownership.Settles with PastValues, OriginalJudge, and ValueExtension so value attachment and partial-alignment safeguards survive physical embedding.

## 4. Verified Headline Theorems

- [`share_guaranteed_iff`](../../../Rati/Irrationality/Pull.lean#L257) (`reach: model`, `scope: general`) — Concave sharing guarantees a positive share at every scale iff its elasticity pull is bounded.
- [`OriginalJudge.keeps_iff`](../../../Rati/Irrationality/OriginalJudge.lean#L134) (`reach: broad`, `scope: general`) — Coinductive characterization of when an original judge stays in charge across arbitrary successor chains.
- [`Reasons.safe_iff`](../../../Rati/Irrationality/Reasons.lean#L124) (`reach: broad`, `scope: general`) — Mistakes about what counts as a reason are safe iff no unendorsed lever is treated as a reason.
- [`budget_loss`](../../../Rati/Irrationality/WrongValues.lean#L81) (`reach: model`, `scope: general`) — Wrong log-weights incur an exact KL-divergence budget loss.
- [`ontology_mismatch_regret_le`](../../../Rati/Irrationality/OntologyAndDrift.lean#L91) (`reach: broad`, `scope: finite`) — Regret from optimizing a coarse abstraction is bounded by intra-fiber value variation.
- [`quantilizePolicy_event_le`](../../../Rati/Irrationality/QuantilizerBounds.lean#L54) (`reach: model`, `scope: finite`) — Quantilization caps every bad-event amplification factor at 1/q regardless of proxy distortion.
- [`cycle_certifies_irrationality`](../../../Rati/Irrationality/Noticing.lean#L141) (`reach: broad`, `scope: general`) — Revealed-preference cycles certify irrationality without knowing the utility function.
- [`nashMetaObj_scale_shift_inv`](../../../Rati/Irrationality/NormativeUncertainty.lean#L371) (`reach: model`, `scope: general`) — Nash/log meta-aggregation over moral theories is invariant to positive affine rescaling.
- [`bma_closedLoopRegret_le`](../../../Rati/Irrationality/ClosedLoop.lean#L559) (`reach: model`, `scope: finite`) — Uncertainty over human planning biases translates directly into closed-loop Bayes regret bounds.
- [`offSwitch_boltz_phase_transition`](../../../Rati/Irrationality/Corrigibility.lean#L399) (`reach: model`, `scope: finite`) — Unique sharp Boltzmann rationality threshold for deferring to a human off-switch.
- [`CorrectionBasin.basin`](../../../Rati/Bridge/CorrectionBasin.lean#L198) (`reach: model`, `scope: general`) — Local disputed-error and incentive bounds yield a geometric correction basin across successors.
- [`HumanCare.commitment_gap`](../../../Rati/Bridge/HumanCare.lean#L367) (`reach: example`, `scope: finite`) — Caring about a person's outcomes does not automatically make leaving them authority optimal.
- [`PreferenceFoundations.sen_alpha_beta_fin_iff_completePreorder`](../../../Rati/Values/PreferenceFoundations.lean#L223) (`reach: broad`, `scope: general`) — Exact Sen alpha + beta characterization of complete-preorder choice on finite menus (arbitrary Type*).
- [`PreferenceFoundations.undominatedChoice_nonempty_iff_acyclic`](../../../Rati/Values/PreferenceFoundations.lean#L379) (`reach: broad`, `scope: general`) — Sen acyclicity theorem: undominated choice is nonempty on all finite menus iff strict preference is acyclic.
- [`PreferenceFoundations.cone_sweetening_stays_incomp`](../../../Rati/Values/PreferenceFoundations.lean#L623) (`reach: broad`, `scope: general`) — Epistemic/reflective uncertainty over scalar consequentialist utilities automatically produces sweetening-resistant incomparability over mixtures.
- [`PreferenceFoundations.credal_belief_eq_value_cone_cond`](../../../Rati/Values/PreferenceFoundations.lean#L759) (`reach: broad`, `scope: general`) — Exact belief-value rotation duality survives Bayesian conditioning for unanimity cones (contrasting with intervention and conditioned-maximin breaks).
- [`PreferenceFoundations.sophisticated_never_pumped_chain`](../../../Rati/Values/PreferenceFoundations.lean#L1123) (`reach: broad`, `scope: general`) — Sophisticated backward induction is unconditionally immune to every finite offer-chain pump even with cycles.
- [`PreferenceFoundations.monotone_cone_never_strictly_dominated`](../../../Rati/Values/PreferenceFoundations.lean#L1252) (`reach: broad`, `scope: general`) — Path-dependent revealed-cone commitment blocks every strictly U0-dominated sequential pump without premature scalarization or Bewley paralysis.
- [`PreferenceFoundations.foreign_tiebreak_early_lockin`](../../../Rati/Values/PreferenceFoundations.lean#L1410) (`reach: model`, `scope: finite`) — A foreign value steering a single unit-stakes incomparable tie-break under monotone commitment permanently prunes U_H and forces arbitrarily large regret M later.

## 5. Relevant Frontiers

- **`p1-human-values`** (`P1` · `open` · owner: unassigned) — Human values: partial alignment, incomplete preferences & reflection
  - *Done when:* General polymorphic Lean theorems (scope: general/finite, reach: broad/model) across three tracks: (1) partial-alignment robustness against near misses, indifferent harm, multi-step leaks, and extra foreign values beyond log-scalar utilities; (2) incomplete/partial-preorder decision & bargaining theory without forced scalarization; (3) open-ended reflection & ontology-splitting value stability bridged into at least two other pillars.
  - *Anti-goals:* Do not reduce human values to 2-state numerical toys or assume fixed scalar utilities everywhere without studying where scalarization fails.
- **`p1-slt-for-theory`** (`P1` · `open` · owner: unassigned) — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT
  - *Done when:* General theorems directly engaging vendor/slt (SLT.FreeEnergy / SLT.VolumeScaling / SLT.BayesGibbs): (A) competing-singularity phase-transition framework applied to dynamical concept condensation or value-basin switches + first genuine singular witness discharging SLT.free_energy_formula; (B) non-asymptotic multiplier-ideal / sublevel-filtration / tropicalization complexity geometry bridged into LogicalInduction (UniversalPrior / InfraLI).
  - *Anti-goals:* Zero 1D binary tanh/DiscountProbe micro-files; do not model contemporary neural architectures purely for their own sake unless required to unlock a theoretical bridge.
- **`p1-when-game-theory-applies`** (`P1` · `open` · owner: unassigned) — Endogenous boundaries & the validity limits of game theory
  - *Done when:* General theorems deriving player boundaries/lineages from Patterns/Physics dynamics into Bargaining (Splitting / CarvingInvariance / HierarchicalROSE / NTUContact), unifying the validity/failure regimes, and extending bargaining to bounded logical-inductor and incomplete-value agents.
  - *Anti-goals:* Do not assume fixed player sets Fin n when the core question is how parties emerge or split.
- **`p2-lesswrong-frontiers`** (`P2` · `open` · owner: unassigned) — Broader LessWrong / alignment formalizations
  - *Done when:* General polymorphic formulations cleanly wired into existing pillars rather than isolated standalone toys.
  - *Anti-goals:* Avoid shallow transcriptions of informal posts without surfacing hidden assumptions and sharp counterexamples.
- **`p2-empirical-ml`** (`P2` · `parked` · owner: unassigned) — Empirical ML & neural-network targets
  - *Done when:* Unparked only after P1 fronts identify specific, falsifiable empirical targets where experiments resolve genuine theoretical uncertainty.
  - *Anti-goals:* Do not write ad-hoc ML benchmarks before theory specifies what to measure.
