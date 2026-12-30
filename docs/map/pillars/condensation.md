# Condensation & Shared Concepts (`condensation`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `active` · **Core:** 410 files (38,624 L, avg 94 L/file) · **Sprawl:** 0 files (cap 0)

**Summary:** General finite information theory and concept bridges (410 files; noisy-parity and Bernoulli-factory sprawl pruned): Eisenstat finite condensation (Gacs-Korner common part, S5 common knowledge equivalence, asymptotic noisy LearnablePart, submodular lattice rank inequality, Caratheodory support bound, continuity of bestExcess), two-reader Gray-Wyner tension, multi-letter block gap, sharp sublinear k(n)/n -> 0 cutoff, universal/adaptive histogram archives with exact o(sqrt(n)) vs Omega(sqrt(n)) fitting dichotomy, plus ConceptMarket/ConceptTransfer/ContextLearning bridges.

**Main gaps:** Breaking out of finite discrete lookup tables + Classical.choose; continuous/noisy Natural Abstractions; dynamical concept formation via SLT phase transitions; connecting value-preserving abstractions to human values; consolidating the 410 small core files into cohesive modules.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Condensation & Shared Concepts"]
    A0["● solid: Eisenstat condensation, Gray-Wyner tension & universal archives"]
    P --> A0
    A1["◌ unexplored: Continuous / noisy Natural Abstractions & dynamical emergence"]
    P --> A1
    B0["Logical Induction, Online Calibration & Infra-RL (partial)"]
    P --> B0
    B1["Singular Learning Theory (stub)"]
    P -.-> B1
    B2["Human Values, Representation & Alignment (partial)"]
    P --> B2
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Continuous / noisy Natural Abstractions & dynamical emergence** (`continuous-natural-abstractions`) | `◌ unexplored` | **P1** | Only discrete LearnablePart and finite Approximate/Transfer inequalities. | No continuous / Gaussian / redundant-sensor Natural Abstractions theory (Wentworth), no dynamical condensation driven by SLT phase transitions, and no link to value-preserving abstractions. |
| **Eisenstat condensation, Gray-Wyner tension & universal archives** (`finite-core-and-archives`) | `● solid` | **P2** | CommonPart, S5 CommonKnowledge, noisy LearnablePart, Canonical, Approximate, Transfer, SupportBound, Gray-Wyner TwoReaderTension, BlockGap, ExactOrder, UniformArchive, FittingCriterion, Disclosure. | Over-fragmented into 410 ~94-line files; restricted to finite discrete alphabets and noncomputable Classical.choose tables. |

## 3. Cross-Pillar Bridges

- **↔ [`logical-induction`](logical-induction.md)** (`P1` · `partial`) — Anchors: [CommonKnowledge.lean](../../../Rati/Condensation/CommonKnowledge.lean), [ConceptMarket.lean](../../../Rati/Condensation/ConceptMarket.lean), [ConceptTransfer.lean](../../../Rati/Condensation/ConceptTransfer.lean), [ContextLearning.lean](../../../Rati/Condensation/ContextLearning.lean), [ConceptInductor.lean](../../../Rati/Bridge/ConceptInductor.lean), [LemmaReuse.lean](../../../Rati/Bridge/LemmaReuse.lean)
  - *Question:* How does concept formation / condensation make Logical Induction computationally efficient by discovering compact reusable ExpressibleFeatures?
  - *Next:* Push beyond finite partition tables in ConceptTransfer/ContextLearning to connect Condensation (Approximate / Transfer / LearnablePart / spectral slow modes) directly into LogicalInduction (Features / BudgetedOnline / Omniprediction / CoTrainedLIA) with provable exploitation-vs-compression bounds.
- **↔ [`slt`](slt.md)** (`P1` · `stub`) — Anchors: [InductionConcept.lean](../../../RatiSLT/InductionConcept.lean), [InductionReuse.lean](../../../RatiSLT/InductionReuse.lean)
  - *Question:* Are Watanabe Bayesian phase transitions the dynamical mechanism by which shared concepts condense in learning systems?
  - *Next:* Formalize competing singular basins (W_1, lambda_1, L_1) vs (W_2, lambda_2, L_2) under SLT.FreeEnergy and characterize when posterior phase switches cause coarse-grained shared observables (Condensation.LearnablePart) to emerge or jump.
- **↔ [`human-values`](human-values.md)** (`P1` · `partial`) — Anchors: [OntologySplitting.lean](../../../Rati/Values/OntologySplitting.lean), [QuantitativeSplitting.lean](../../../Rati/Values/QuantitativeSplitting.lean)
  - *Question:* Which learned concepts preserve what humans actually value, and how do ontology cracks or concept splits distort partial alignment?
  - *Next:* Extend exact and quantitative Condensation bridges (CommonPart, LearnablePart, Transfer, Coupling, Pythagorean Dirichlet energy drop) to continuous/Gaussian Natural Abstractions and dynamical concept splits driven by SLT phase transitions.

## 4. Verified Headline Theorems

- [`Canonical.canonical_iff`](../../../Rati/Condensation/Canonical.lean#L114) (`reach: broad`, `scope: finite`) — Finite observation family admits a perfect condensation iff its Gacs-Korner common part is perfect.
- [`CommonKnowledge.knowledge_iff`](../../../Rati/Condensation/CommonKnowledge.lean#L33) (`reach: broad`, `scope: finite`) — Equivalence between Gacs-Korner common part and S5 Aumann common knowledge.
- [`LearnablePart.learns_iff`](../../../Rati/Condensation/LearnablePart.lean#L40) (`reach: broad`, `scope: general`) — Asymptotic noisy-channel generalization of common part via persistent TV non-separation.
- [`TwoReaderTension.tied_iff`](../../../Rati/Condensation/TwoReaderTension.lean#L91) (`reach: broad`, `scope: finite`) — The three two-reader storage excesses tie iff both readers share exactly I(X;Y) with the shared record.
- [`UniformArchive.adaptive_archive`](../../../Rati/Condensation/UniformArchive.lean#L81) (`reach: broad`, `scope: finite`) — Single deterministic histogram archive achieves statistical reuse, O(log n) fixed-law overhead, and uniform o(sqrt(n)) overhead.
- [`FittingCriterion.dichotomy`](../../../Rati/Condensation/FittingCriterion.lean#L73) (`reach: broad`, `scope: finite`) — Exact iff dichotomy between uniform o(sqrt(n)) and Omega(sqrt(n)) archive fitting bias via unique supporting scores.

## 5. Relevant Frontiers

- **`p1-human-values`** (`P1` · `open` · owner: unassigned) — Human values: partial alignment, incomplete preferences & reflection
  - *Done when:* General polymorphic Lean theorems (scope: general/finite, reach: broad/model) across three tracks: (1) partial-alignment robustness against near misses, indifferent harm, multi-step leaks, and extra foreign values beyond log-scalar utilities; (2) incomplete/partial-preorder decision & bargaining theory without forced scalarization; (3) open-ended reflection & ontology-splitting value stability bridged into at least two other pillars.
  - *Anti-goals:* Do not reduce human values to 2-state numerical toys or assume fixed scalar utilities everywhere without studying where scalarization fails.
- **`p1-slt-for-theory`** (`P1` · `open` · owner: unassigned) — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT
  - *Done when:* General theorems directly engaging vendor/slt (SLT.FreeEnergy / SLT.VolumeScaling / SLT.BayesGibbs): (A) competing-singularity phase-transition framework applied to dynamical concept condensation or value-basin switches + first genuine singular witness discharging SLT.free_energy_formula; (B) non-asymptotic multiplier-ideal / sublevel-filtration / tropicalization complexity geometry bridged into LogicalInduction (UniversalPrior / InfraLI).
  - *Anti-goals:* Zero 1D binary tanh/DiscountProbe micro-files; do not model contemporary neural architectures purely for their own sake unless required to unlock a theoretical bridge.
- **`p1-concepts-for-li`** (`P1` · `open` · owner: unassigned) — Concept formation & condensation for Logical Induction efficiency
  - *Done when:* General bridge theorems connecting Condensation (Approximate / Transfer / LearnablePart / spectral slow modes) to LogicalInduction (Features / BudgetedOnline / Omniprediction / CoTrainedLIA), replacing pre-fixed [Fintype i] critic lists with dynamically condensed feature bases and bounding the resulting exploitation/regret gap.
  - *Anti-goals:* No 2-bit noisy-parity, Bernoulli-factory, or 100-line micro-file sprawl chains.
- **`p2-lesswrong-frontiers`** (`P2` · `open` · owner: unassigned) — Broader LessWrong / alignment formalizations
  - *Done when:* General polymorphic formulations cleanly wired into existing pillars rather than isolated standalone toys.
  - *Anti-goals:* Avoid shallow transcriptions of informal posts without surfacing hidden assumptions and sharp counterexamples.
- **`p2-empirical-ml`** (`P2` · `parked` · owner: unassigned) — Empirical ML & neural-network targets
  - *Done when:* Unparked only after P1 fronts identify specific, falsifiable empirical targets where experiments resolve genuine theoretical uncertainty.
  - *Anti-goals:* Do not write ad-hoc ML benchmarks before theory specifies what to measure.

## 6. Pruning History & Queue

- **`condensation-parity-bernoulli`** (`done`, ~1497 files) — Archived at archive/pre-prune-2026-12-29; kept 410 general condensation / Gray-Wyner / universal-archive / ConceptMarket core files.
