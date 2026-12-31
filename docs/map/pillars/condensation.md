# Condensation & Shared Concepts (`condensation`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `active` · **Core:** 410 files (38,624 L, avg 94 L/file) · **Sprawl:** 0 files (cap 0)

**Summary:** General finite information theory and concept bridges (410 files; noisy-parity and Bernoulli-factory sprawl pruned): Eisenstat finite condensation (Gacs-Korner common part, S5 common knowledge equivalence, asymptotic noisy LearnablePart, submodular lattice rank inequality, Caratheodory support bound, continuity of bestExcess), two-reader Gray-Wyner tension, multi-letter block gap, sharp sublinear k(n)/n -> 0 cutoff, universal/adaptive histogram archives with exact o(sqrt(n)) vs Omega(sqrt(n)) fitting dichotomy, plus ConceptMarket/ConceptTransfer/ContextLearning bridges.

**Main gaps:** Breaking out of finite discrete lookup tables + Classical.choose; continuous/noisy Natural Abstractions; extending SLT posterior readers to continuous reports; connecting value-preserving abstractions to human values; consolidating the 410 small core files into cohesive modules.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Condensation & Shared Concepts"]
    A0["● solid: Eisenstat condensation, Gray-Wyner tension & universal archives"]
    P --> A0
    A1["◐ thin: Continuous / noisy Natural Abstractions & dynamical emergence"]
    P --> A1
    B0["Logical Induction, Online Calibration & Infra-RL (partial)"]
    P --> B0
    B1["Singular Learning Theory (partial)"]
    P --> B1
    B2["Human Values, Representation & Alignment (partial)"]
    P --> B2
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Continuous / noisy Natural Abstractions & dynamical emergence** (`continuous-natural-abstractions`) | `◐ thin` | **P1** | Empirical SLT determines persistent overlap of a single averaged draw and bounded noisy panels conditional on one public training stream. For arbitrary world spaces the simultaneous recurrence graph controls emergence at the square-root transition. For growing panels with the common sample hidden, empirical posterior gates of calibrated size give two exact sample thresholds and an intermediate common part. Arbitrary fluctuating posterior shares now have an exact test against the background, with a single noise threshold above the logarithmic crossover. Convex cancellation can give a strict detection gain from pooling distinct references. | Unknown-strength signals on common rays, continuous or redundant sensors, and links to value-preserving abstractions remain open. |
| **Eisenstat condensation, Gray-Wyner tension & universal archives** (`finite-core-and-archives`) | `● solid` | **P2** | CommonPart, S5 CommonKnowledge, noisy LearnablePart, Canonical, Approximate, Transfer, SupportBound, Gray-Wyner TwoReaderTension, BlockGap, ExactOrder, UniformArchive, FittingCriterion, Disclosure. | Over-fragmented into 410 ~94-line files; restricted to finite discrete alphabets and noncomputable Classical.choose tables. |

## 3. Cross-Pillar Bridges

- **↔ [`logical-induction`](logical-induction.md)** (`P1` · `partial`) — Anchors: [CommonKnowledge.lean](../../../Rati/Condensation/CommonKnowledge.lean), [ConceptMarket.lean](../../../Rati/Condensation/ConceptMarket.lean), [ConceptTransfer.lean](../../../Rati/Condensation/ConceptTransfer.lean), [ContextLearning.lean](../../../Rati/Condensation/ContextLearning.lean), [ConceptInductor.lean](../../../Rati/Bridge/ConceptInductor.lean), [LemmaReuse.lean](../../../Rati/Bridge/LemmaReuse.lean)
  - *Question:* How does concept formation / condensation make Logical Induction computationally efficient by discovering compact reusable ExpressibleFeatures?
  - *Next:* Push beyond finite partition tables in ConceptTransfer/ContextLearning to connect Condensation (Approximate / Transfer / LearnablePart / spectral slow modes) directly into LogicalInduction (Features / BudgetedOnline / Omniprediction / CoTrainedLIA) with provable exploitation-vs-compression bounds.
- **↔ [`slt`](slt.md)** (`P1` · `partial`) — Anchors: [Condensation.lean](../../../RatiSLT/Phase/Condensation.lean), [Decisions.lean](../../../RatiSLT/Phase/Decisions.lean), [Visibility.lean](../../../RatiSLT/Phase/Visibility.lean), [GibbsFamily.lean](../../../RatiSLT/Phase/GibbsFamily.lean), [Analytic.lean](../../../RatiSLT/Analytic.lean), [Critical.lean](../../../RatiSLT/Analytic/Critical.lean), [Synchrony.lean](../../../RatiSLT/Phase/Synchrony.lean), [Readers.lean](../../../RatiSLT/Analytic/Readers.lean), [Panels.lean](../../../RatiSLT/Phase/Panels.lean), [Panels.lean](../../../RatiSLT/Analytic/Panels.lean), [Margins.lean](../../../RatiSLT/Phase/Margins.lean), [Detection.lean](../../../RatiSLT/Phase/Detection.lean), [Margins.lean](../../../RatiSLT/Analytic/Margins.lean), [Pooling.lean](../../../RatiSLT/Phase/Pooling.lean), [Pooling.lean](../../../RatiSLT/Analytic/Pooling.lean), [Hidden.lean](../../../RatiSLT/Phase/Hidden.lean), [Readout.lean](../../../RatiSLT/Analytic/Readout.lean), [Detection.lean](../../../RatiSLT/Analytic/Detection.lean), [PanelExperiment.lean](../../../RatiSLT/Analytic/PanelExperiment.lean), [PanelOrder.lean](../../../RatiSLT/Analytic/PanelOrder.lean), [Quarter.lean](../../../RatiSLT/Analytic/Quarter.lean), [MarkedExperiment.lean](../../../RatiSLT/Analytic/MarkedExperiment.lean), [Novel.lean](../../../RatiSLT/Analytic/Novel.lean), [SharedMarks.lean](../../../RatiSLT/Analytic/SharedMarks.lean), [GaussianWindow.lean](../../../RatiSLT/Analytic/GaussianWindow.lean), [Hierarchy.lean](../../../RatiSLT/Phase/Hierarchy.lean), [AnnealedPanel.lean](../../../RatiSLT/Analytic/AnnealedPanel.lean), [RadialCompetition.lean](../../../RatiSLTExamples/RadialCompetition.lean), [PhaseTransition.lean](../../../RatiSLTExamples/PhaseTransition.lean), [SharedPassage.lean](../../../RatiSLT/Analytic/SharedPassage.lean), [LearnablePart.lean](../../../Rati/Condensation/LearnablePart.lean)
  - *Question:* When do Bayesian phase transitions create shared observables for readers of a singular posterior?
  - *Next:* The bridge computes the learnable part, fixed-tolerance sample-size jumps and actual posterior report values. Conditional certification channels now have a joint law for first and permanent partition changes from a tuned prefix, with every tied slow reader in the maximum. At critical cooling it classifies stable reports on individual paths through conditional means at the optimal references. Bounded panels conditional on the same training stream have an exact simultaneous recurrence test. With the training sample hidden, calibrated posterior gates yield separate thresholds for new symbols and frequency changes. Random amplitudes now give exact tests against background or along separable directions. Arbitrary competing subfamilies have an exact geometric detection criterion and a strict pooling gain. The uniform affinity test now handles overlapping directions for arbitrary mixtures. Sensor projections of the linear and quadratic responses decide the exact sampling thresholds against the baseline. The Gaussian shift experiment gives the full critical risk curve on fixed support. At common profiles quarter-power means recover these panel laws in total variation. The marked Poisson and Gaussian curves give sharp width constants even when signals share rare reports. The intermediate label and remaining Gaussian decision are identified at the second threshold. Distinct disclosure orders now yield the common partition for arbitrary reader schedules, with a sharp simultaneous realization on one posterior. Handle random ordinary shifts dependent on unbounded mark counts.
- **↔ [`human-values`](human-values.md)** (`P1` · `partial`) — Anchors: [OntologySplitting.lean](../../../Rati/Values/OntologySplitting.lean), [QuantitativeSplitting.lean](../../../Rati/Values/QuantitativeSplitting.lean), [DecisionSplitting.lean](../../../Rati/Values/DecisionSplitting.lean), [Decisions.lean](../../../RatiSLT/Phase/Decisions.lean)
  - *Question:* Which learned concepts preserve what humans actually value, and how do ontology cracks or concept splits distort partial alignment?
  - *Next:* Finite value splits driven by singular posterior transitions have exact decision tests and sharp energy bounds. Extend these results to continuous reports and Gaussian Natural Abstractions.

## 4. Verified Headline Theorems

- [`Canonical.canonical_iff`](../../../Rati/Condensation/Canonical.lean#L114) (`reach: broad`, `scope: finite`) — Finite observation family admits a perfect condensation iff its Gacs-Korner common part is perfect.
- [`CommonKnowledge.knowledge_iff`](../../../Rati/Condensation/CommonKnowledge.lean#L33) (`reach: broad`, `scope: finite`) — Equivalence between Gacs-Korner common part and S5 Aumann common knowledge.
- [`LearnablePart.learns_iff`](../../../Rati/Condensation/LearnablePart.lean#L40) (`reach: broad`, `scope: general`) — Asymptotic noisy-channel generalization of common part via persistent TV non-separation.
- [`Condensation.learnablePart_eq_components`](../../../RatiSLT/Phase/Condensation.lean#L259) (`reach: broad`, `scope: finite`) — With arbitrary worlds and finite noisy sensors, the posterior readers' common observable is exactly the component partition of their possible-report overlap graph.
- [`Analytic.learnablePart_vertices`](../../../RatiSLT/Analytic.lean#L263) (`reach: broad`, `scope: finite`) — The empirical SLT bridge computes that graph from loss, log likelihood vertices, RLCT, multiplicity and sensor support.
- [`Analytic.common_part`](../../../RatiSLT/Analytic.lean#L907) (`reach: broad`, `scope: finite`) — Across a family of singular readers, the labels that miss a switch for any reader pool with the common baseline, even for infinite world spaces.
- [`Condensation.partition_window`](../../../RatiSLT/Phase/Condensation.lean#L812) (`reach: broad`, `scope: finite`) — For any interior overlap tolerance the finite-sample partition of posterior reports equals the common part of predicted labels outside bounded log-odds windows.
- [`Condensation.sample_size_jump`](../../../RatiSLT/Phase/Condensation.lean#L866) (`reach: broad`, `scope: finite`) — With a fixed sufficiently small loss gap, the early partition is trivial and the late partition equals the learnable part of the target reports.
- [`Phase/Decisions.individual_not_shared`](../../../RatiSLT/Phase/Decisions.lean#L501) (`reach: broad`, `scope: finite`) — Every reader can learn a robust answer to its own question although no two can jointly learn a robust answer in the fixed-gap posterior experiment.
- [`PhaseTransition.partition_bracket`](../../../RatiSLTExamples/PhaseTransition.lean#L427) (`reach: model`, `scope: finite`) — The largest multiplicity disadvantage among readers controls the second-order sample size for a shared Boolean label in competing normal crossings.
- [`PhaseTransition.learnablePart_jump`](../../../RatiSLTExamples/PhaseTransition.lean#L543) (`reach: model`, `scope: finite`) — For competing normal crossings, the shared partition jumps from trivial to the target fibers at beta = 1/4 with an exact multiplicity rule at equality.
- [`TwoReaderTension.tied_iff`](../../../Rati/Condensation/TwoReaderTension.lean#L91) (`reach: broad`, `scope: finite`) — The three two-reader storage excesses tie iff both readers share exactly I(X;Y) with the shared record.
- [`UniformArchive.adaptive_archive`](../../../Rati/Condensation/UniformArchive.lean#L81) (`reach: broad`, `scope: finite`) — Single deterministic histogram archive achieves statistical reuse, O(log n) fixed-law overhead, and uniform o(sqrt(n)) overhead.
- [`FittingCriterion.dichotomy`](../../../Rati/Condensation/FittingCriterion.lean#L73) (`reach: broad`, `scope: finite`) — Exact iff dichotomy between uniform o(sqrt(n)) and Omega(sqrt(n)) archive fitting bias via unique supporting scores.

## 5. Relevant Frontiers

- **`p1-human-values`** (`P1` · `open` · owner: unassigned) — Human values: partial alignment, incomplete preferences & reflection
  - *Done when:* General polymorphic Lean theorems (scope: general/finite, reach: broad/model) across three tracks: (1) partial-alignment robustness against near misses, indifferent harm, multi-step leaks, and extra foreign values beyond log-scalar utilities; (2) incomplete/partial-preorder decision & bargaining theory without forced scalarization; (3) open-ended reflection & ontology-splitting value stability bridged into at least two other pillars.
  - *Anti-goals:* Do not reduce human values to 2-state numerical toys or assume fixed scalar utilities everywhere without studying where scalarization fails.
- **`p1-slt-for-theory`** (`P1` · `open` · owner: unassigned) — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT
  - *Done when:* Track A now covers finite competing empirical basins, Gaussian selection with incompatible references, joint residual and expectation laws, and fixed and adaptive temperature diagrams. The finite-variance iterated-logarithm law gives the exact joint set of recurrent reference excursions and the earliest random limiting mixtures. Common minimizing faces classify mixtures reachable under subleading charges. At third moments explicit RLCT and multiplicity cutoffs decide permanent concentration, with every posterior share recurring at equality despite concentration in probability. Sharp normal-crossing models realize value and bias confounding, successive decisions, and recurring market and observable changes. Regular crossings, higher contacts and tuned sample-size sweeps have joint location and count laws. Shared recovery times follow from first and permanent crossings. Joint WBIC fluctuations, reference-free estimation and almost-sure recovery on general observation spaces connect the theory to posterior measurements. Hidden reports have exact information thresholds, Gaussian and rare-symbol experiments and a hierarchy of common partitions. All logarithmic coefficients at the leading pole transfer to empirical decisions. An intrinsic Newton polygon bounds the number and orders of switching scales. Normalized examples attain the joint multiplicity and Taylor-degree bounds for any finite list of increasing positive rational scales. Two-term faces have exact switch probabilities, localization and asymptotic uniqueness. Track B gives sublevel budgets at every finite resolution, Blackwell separation tests and weighted ideals for empirical disclosure. Dated portfolios admit exact criteria with review-density shifts, including conflicting references through the square-root scale, vertex families above it and guarantees under InfraLI widening. The tracks meet in sublevel formulas for competition and cancellation. Extend to universal priors, unknown terminal outcomes, interior reference charges and finer analytic jumping loci.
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
