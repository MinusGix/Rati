# Singular Learning Theory (`slt`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `active` · **Core:** 38 files (4,007 L, avg 105 L/file) · **Sprawl:** 11 files (cap 11)

**Summary:** Full, comparator-verified Watanabe [Wat09] foundation vendored in vendor/slt/ (75K lines + 421K lines of Hironaka: global resolution, zeta meromorphic continuation, Watanabe free energy, Bayes/Gibbs equations of state, and 53-file VolumeScaling library), plus clean RatiSLT bridges (KL excess loss, batching invariance, Blackwell RLCT monotonicity, cost-weighted Laplace/free-energy rates, ProductCoin, and the 25-file SLT <-> LI <-> Concept Reuse bridge).

**Main gaps:** Competing-singularity Bayesian phase transitions driving dynamical concept/belief/value shifts (Track A); non-asymptotic structural SLT via multiplier ideals / sublevel filtrations / tropicalization inside Logical Induction & InfraLI (Track B); first genuine singular witness discharging SLT.free_energy_formula; decoupling the 11 residual DiscountProbe deps of Induction*.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Singular Learning Theory"]
    A0["● solid: Vendored Watanabe [Wat09] & VolumeScaling foundations"]
    P --> A0
    A1["◐ thin: Blackwell, batching & deterministic Gibbs <-> LI bridge"]
    P --> A1
    A2["◌ unexplored: Competing-singularity phase transitions (concepts & values)"]
    P --> A2
    A3["◌ unexplored: Non-asymptotic / structural SLT (multiplier ideals & tropicalization)"]
    P --> A3
    B0["Logical Induction, Online Calibration & Infra-RL (partial)"]
    P --> B0
    B1["Condensation & Shared Concepts (stub)"]
    P -.-> B1
    B2["Human Values, Representation & Alignment (none)"]
    P -.-> B2
    B3["ml-models (none)"]
    P -.-> B3
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Competing-singularity phase transitions (concepts & values)** (`phase-transitions`) | `◌ unexplored` | **P1** | Nothing formalized yet beyond single-singularity asymptotics in vendor/slt. | Core Track A target: formalize competing local singularities (W_i, lambda_i, L_i) with F_n(W_i) ~ n L_i + lambda_i log n driving sharp phase transitions in n or beta — illuminating dynamical concept condensation and benign-vs-misaligned value-basin switches. |
| **Non-asymptotic / structural SLT (multiplier ideals & tropicalization)** (`structural-nonasymptotic`) | `◌ unexplored` | **P1** | Nothing formalized yet (sketched in docs/VISION.md). | Core Track B target: formulate RLCT / jumping numbers via multiplier ideals, sublevel filtrations U_eps = {K < eps} as pro-objects / sublocales, and tropicalization of Bayesian inference as beta -> infinity — connecting singular geometry directly to Logical Induction & Infra-Bayesianism without n -> infinity asymptotics. |
| **Blackwell, batching & deterministic Gibbs <-> LI bridge** (`gibbs-li-bridge`) | `◐ thin` | **P1** | KL excess loss, batching invariance, Blackwell RLCT monotonicity, cost-weighted Laplace/FreeEnergy wrappers, and Induction* capital/query/concept-search duality. | Induction* uses deterministic population Gibbs weights rather than stochastic empirical free energy; Analytic.lean has zero singular model instantiations. |
| **Vendored Watanabe [Wat09] & VolumeScaling foundations** (`watanabe-foundations`) | `● solid` | **P2** | 43/43 comparator theorems in vendor/slt (resolution via Hironaka, zeta poles, empirical processes, Watanabe free energy, Bayes/Gibbs equations of state, 53-file VolumeScaling calculus). | Zero singular witnesses discharging free_energy_formula (only regular 1D coin in Witnesses.lean); no WAIC/WBIC. |

## 3. Cross-Pillar Bridges

- **↔ [`logical-induction`](logical-induction.md)** (`P1` · `partial`) — Anchors: [InductionEvidence.lean](../../../RatiSLT/InductionEvidence.lean), [InductionThreshold.lean](../../../RatiSLT/InductionThreshold.lean), [InductionQuery.lean](../../../RatiSLT/InductionQuery.lean), [InductionProduct.lean](../../../RatiSLTExamples/InductionProduct.lean)
  - *Question:* How do singular learning geometry (RLCT, Watanabe free energy, phase transitions, multiplier ideals / tropicalization) reshape Logical Induction, universal priors, and belief formation?
  - *Next:* Extend deterministic Gibbs Induction* in two directions: (A) stochastic empirical SLT.FreeEnergy & competing-singularity belief phase transitions inside UniversalPrior/InfraLI; (B) non-asymptotic multiplier-ideal / sublevel-filtration / tropical complexity measures replacing discrete prefix length.
- **↔ [`condensation`](condensation.md)** (`P1` · `stub`) — Anchors: [InductionConcept.lean](../../../RatiSLT/InductionConcept.lean), [InductionReuse.lean](../../../RatiSLT/InductionReuse.lean)
  - *Question:* Are Watanabe Bayesian phase transitions the dynamical mechanism by which shared concepts condense in learning systems?
  - *Next:* Formalize competing singular basins (W_1, lambda_1, L_1) vs (W_2, lambda_2, L_2) under SLT.FreeEnergy and characterize when posterior phase switches cause coarse-grained shared observables (Condensation.LearnablePart) to emerge or jump.
- **↔ [`human-values`](human-values.md)** (`P1` · `none`) — Anchors: *(none)*
  - *Question:* How do singular geometries and phase transitions affect reward identifiability, near-miss value generalization, and benign-vs-misaligned basin switches?
  - *Next:* Build genuine singular parameter spaces of (theta, psi) value/bias models using vendor/slt (FreeEnergy & BayesGibbs), analyzing phase transitions between benign, partially aligned, and deceptive value basins.
- **↔ `ml-models`** (`P2` · `none`) — Anchors: *(none)*
  - *Question:* Which theoretical theorems from SLT, Condensation, and Logical Induction yield sharp, falsifiable empirical targets on real neural networks?
  - *Next:* Parked until P1 theoretical bridges produce crisp empirical predictions.

## 4. Verified Headline Theorems

- [`FreeEnergy.free_energy_formula`](../../../vendor/slt/SLT/FreeEnergy.lean#L936) (`reach: broad`, `scope: general`) — Watanabe Main Theorem 6.2 in vendor/slt: asymptotic free energy expansion governed by RLCT lambda and multiplicity m.
- [`equations_of_state`](../../../vendor/slt/SLT/BayesGibbs.lean#L285) (`reach: broad`, `scope: general`) — Watanabe Main Theorem 6.3 in vendor/slt: Bayes/Gibbs generalization and training error equations of state.
- [`zetaFunction_meromorphic_continuation`](../../../vendor/slt/SLT/SingularIntegrals/Zeta.lean#L42) (`reach: broad`, `scope: general`) — Meromorphic continuation of Watanabe's zeta function with largest pole -lambda of order m.
- [`Blackwell.exponents_le_of_blackwellDominates`](../../../RatiSLT/Blackwell.lean#L46) (`reach: broad`, `scope: general`) — Blackwell garbling lowers the learning coefficient lambda or raises multiplicity m at equality.
- [`Batching.hasLLCExponentsOn_iid_iff`](../../../RatiSLT/Batching.lean#L34) (`reach: broad`, `scope: general`) — Fixed-size i.i.d. batching preserves both sublevel-volume exponents (lambda, m).
- [`Analytic.temperedCost_rate`](../../../RatiSLT/Analytic.lean#L112) (`reach: broad`, `scope: general`) — Canceling extensive free-energy terms yields exact in-probability posterior cost rates n^(lambda - lambda').
- [`InductionEvidence.optimum`](../../../RatiSLT/InductionEvidence.lean#L75) (`reach: broad`, `scope: general`) — Optimal surviving market capital equals partition-function ratio Z(0)/Z(n) = Theta(n^lambda (log n)^(1-m)).
- [`InductionThreshold.threshold`](../../../RatiSLT/InductionThreshold.lean#L64) (`reach: broad`, `scope: general`) — Exact RLCT phase boundary r*(lambda_g - lambda) <= 1 for unbounded settled gains at scale n^r.
- [`InductionReuse.speedup_iff`](../../../RatiSLT/InductionReuse.lean#L39) (`reach: broad`, `scope: general`) — Exact condition for amortized concept-restricted search to achieve vanishing relative query cost.
- [`ProductCoin.batch_exponents`](../../../RatiSLTExamples/ProductCoin.lean#L43) (`reach: example`, `scope: finite`) — Product coin with excess loss (prod w_i)^2 has RLCT 1/2 and multiplicity d+1.

## 5. Relevant Frontiers

- **`p1-slt-for-theory`** (`P1` · `open` · owner: unassigned) — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT
  - *Done when:* General theorems directly engaging vendor/slt (SLT.FreeEnergy / SLT.VolumeScaling / SLT.BayesGibbs): (A) competing-singularity phase-transition framework applied to dynamical concept condensation or value-basin switches + first genuine singular witness discharging SLT.free_energy_formula; (B) non-asymptotic multiplier-ideal / sublevel-filtration / tropicalization complexity geometry bridged into LogicalInduction (UniversalPrior / InfraLI).
  - *Anti-goals:* Zero 1D binary tanh/DiscountProbe micro-files; do not model contemporary neural architectures purely for their own sake unless required to unlock a theoretical bridge.
- **`p2-empirical-ml`** (`P2` · `parked` · owner: unassigned) — Empirical ML & neural-network targets
  - *Done when:* Unparked only after P1 fronts identify specific, falsifiable empirical targets where experiments resolve genuine theoretical uncertainty.
  - *Anti-goals:* Do not write ad-hoc ML benchmarks before theory specifies what to measure.

## 6. Pruning History & Queue

- **`docs-micro-sprawl`** (`done`, ~299 files) — Archived at archive/pre-prune-2026-12-29; README.md, docs/SLT.md, docs/CONDENSATION_SYNTHESIS.md refreshed.
- **`ratislt-discount-probe`** (`done`, ~1676 files) — Archived at archive/pre-prune-2026-12-29; kept 49 core SLT + Induction* bridge files and rewrote tools/CheckSLT.lean.
