# Pattern Physics, Spatial Worlds & Embodied Control (`patterns-physics`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `sprawling` · **Core:** 71 files (12,341 L, avg 174 L/file) · **Sprawl:** 146 files (cap 146)

**Summary:** Spatial local worlds (Rati/Patterns/: lightcones, observer-free physical tickets, Farkas inside Dutch books, reversible-world Landauer/no-cloning copy costs, lifetime hidden-test imitator bounds) alongside polymorphic discrete-automaton operational factorization (Rati/Physics/: rectangular bands, central Boolean algebras, Stone spectra, erasure-canonical parts, synchronizing guarantees).

**Main gaps:** Unifying Rati/Patterns with Physics/Control and Cartesian/Structure; fixing the "one brain everywhere" single-sensor flaw; noise-tolerant approximate boundaries (erasure faster than k*eps leakage, solving near_views_cancel); pruning ~146 bloated Physics files per PATTERN_PHYSICS_AUDIT.md.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Pattern Physics, Spatial Worlds & Embodied Control"]
    A0["◐ thin: Spatial local worlds & exact operational factorization"]
    P --> A0
    A1["◌ unexplored: Noise-tolerant approximate boundaries & continuous physics"]
    P --> A1
    B0["Bargaining, Game Theory & Mechanism Design (none)"]
    P -.-> B0
    B1["Cybernetics, Feedback & Embedded Self-Modification (stub)"]
    P -.-> B1
    B2["Human Values, Representation & Alignment (stub)"]
    P -.-> B2
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Noise-tolerant approximate boundaries & continuous physics** (`approximate-noisy-boundaries`) | `◌ unexplored` | **P1** | Only the negative warning Reasons.near_views_cancel (exact cuts shatter under infinitesimal noise) and the quantitative conjecture in PATTERN_PHYSICS_AUDIT.md. | Zero probabilistic/noisy operational factorization; need quantitative approximate erasure (erasure rate vs k*eps leakage) and continuous/stochastic physical dynamics. |
| **Spatial local worlds & exact operational factorization** (`spatial-and-exact-control`) | `◐ thin` | **P1** | Rati/Patterns (7 clean spatial/ticket/record/hidden-test modules) and Rati/Physics (polymorphic rectangular bands, central atoms, interchange_of_erasing, synchronizing guarantees). | The two halves are completely disconnected; Physics/Control has the "one brain everywhere" single-sensor flaw and ~146 files of example/checker bloat (PATTERN_PHYSICS_AUDIT.md). |

## 3. Cross-Pillar Bridges

- **↔ [`bargaining`](bargaining.md)** (`P1` · `none`) — Anchors: *(none)*
  - *Question:* When is game theory the right abstraction, and when do physical boundaries make players/lineages intrinsic vs. ambiguous?
  - *Next:* Connect Patterns/World + Physics/ControlDecomposition (interchange_of_erasing) to Bargaining (CarvingInvariance / HierarchicalROSE / Splitting / NTUContact) to derive endogenous player boundaries and unify the four failure regimes of game-theoretic framing.
- **↔ [`cybernetics`](cybernetics.md)** (`P1` · `stub`) — Anchors: [Control.lean](../../../Rati/Bridge/Control.lean)
  - *Question:* How do spatial locality, operational factorization, noise-tolerant approximate boundaries, feedback stability, and physical self-modification fit into one embedded-agent theory?
  - *Next:* Unify Patterns/World + Physics/ControlDecomposition + Cartesian/Structure (rectangular Chu frames), replace "one brain everywhere" with distributed private-sensor parts, prove approximate erasure vs k*eps leakage, and formalize Ashby Requisite Variety, Good Regulator, and mutable-code cybernetics.
- **↔ [`human-values`](human-values.md)** (`P1` · `stub`) — Anchors: [Ownership.lean](../../../Rati/Irrationality/Ownership.lean), [WorldUtility.lean](../../../Rati/Bridge/WorldUtility.lean)
  - *Question:* How do human values, boundaries of ownership, and records of past endorsement attach to physical patterns and mutable hardware?
  - *Next:* Connect Patterns (World / Tickets / Record / Hidden) and Ownership.Settles with PastValues, OriginalJudge, and ValueExtension so value attachment and partial-alignment safeguards survive physical embedding.

## 4. Verified Headline Theorems

- [`World.best_iff`](../../../Rati/Patterns/World.lean#L80) (`reach: broad`, `scope: general`) — Fuzzy boundaries outside a rule's lightcone agree on which rule is optimal.
- [`Tickets.gain_eq`](../../../Rati/Patterns/Tickets.lean#L45) (`reach: broad`, `scope: general`) — Spatial division matters to physical bets solely through honored ticket counts.
- [`Record.copies_cost`](../../../Rati/Patterns/Record.lean#L111) (`reach: broad`, `scope: finite`) — Producing k copies in a reversible local world requires at least k-1 blank initial places.
- [`Hidden.lifetime_le`](../../../Rati/Patterns/Hidden.lean#L161) (`reach: broad`, `scope: finite`) — Worst-case posterior cap c bounds lifetime foolings of a hidden real test by c/(1-c) over arbitrary horizons.
- [`ControlIntrinsic.central_iff`](../../../Rati/Physics/ControlIntrinsic.lean#L103) (`reach: broad`, `scope: general`) — Intrinsic factorization of an abstract plant via central idempotent operations (no finiteness assumed).
- [`DecisionMemory.works_iff_no_obstruction`](../../../Rati/Physics/DecisionMemory.lean#L54) (`reach: broad`, `scope: general`) — A common acceptable action exists per record iff no joint obstruction exists (beyond pairwise compatibility).

## 5. Relevant Frontiers

- **`p1-embodied-physics-cybernetics`** (`P1` · `open` · owner: unassigned) — Unified embodied physics, approximate boundaries & formal cybernetics
  - *Done when:* (1) Unification of Patterns/World + Physics/ControlDecomposition + Cartesian/Structure (fixing "one brain everywhere") + executing PATTERN_PHYSICS_AUDIT.md cleanup; (2) quantitative approximate-erasure theorem (erasure rate vs k*eps leakage, solving near_views_cancel); (3) clean formal Cybernetics core (Requisite Variety, Good Regulator + failure modes, Lyapunov/homeostatic stability, mutable embedded code).
  - *Anti-goals:* Do not build brute-force finite checkers or exact-only deterministic toy circuits.
- **`p1-when-game-theory-applies`** (`P1` · `open` · owner: unassigned) — Endogenous boundaries & the validity limits of game theory
  - *Done when:* General theorems deriving player boundaries/lineages from Patterns/Physics dynamics into Bargaining (Splitting / CarvingInvariance / HierarchicalROSE / NTUContact), unifying the validity/failure regimes, and extending bargaining to bounded logical-inductor and incomplete-value agents.
  - *Anti-goals:* Do not assume fixed player sets Fin n when the core question is how parties emerge or split.
- **`p2-lesswrong-frontiers`** (`P2` · `open` · owner: unassigned) — Broader LessWrong / alignment formalizations
  - *Done when:* General polymorphic formulations cleanly wired into existing pillars rather than isolated standalone toys.
  - *Anti-goals:* Avoid shallow transcriptions of informal posts without surfacing hidden assumptions and sharp counterexamples.

## 6. Pruning History & Queue

- **`physics-audit-cleanup`** (`proposed`, ~146 files) — Tracked alongside p1-embodied-physics-cybernetics: restate core ideas around pool, classified, interchange_of_erasing, and synchronizing guarantees; remove 25 brute-force checker files and 42 worked-example bloat files, unifying with Rati/Patterns/.
