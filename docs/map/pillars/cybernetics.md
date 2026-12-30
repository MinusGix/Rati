# Cybernetics, Feedback & Embedded Self-Modification (`cybernetics`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `early` · **Core:** 12 files (1,627 L, avg 136 L/file) · **Sprawl:** 0 files (cap 0)

**Summary:** Scattered operational building blocks (timed proof-search deadlines, cache/investment trade-offs, discrete Mealy-machine control in Physics/Control, restorative drift in Irrationality/RestoringDrift, correction basins in Bridge/CorrectionBasin, Landauer copy bounds in Patterns/Record).

**Main gaps:** A dedicated formal Cybernetics core: Ashby's Law of Requisite Variety (exact & information-theoretic/noisy), Conant-Ashby Good Regulator Theorem & sharp failure modes, continuous/stochastic Lyapunov & homeostatic stability, thermodynamic/information-processing costs, and physical self-modification where the agent's own code resides inside mutable plant state (breaking Embedded.code_fixed).

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Cybernetics, Feedback & Embedded Self-Modification"]
    A0["◌ unexplored: Requisite Variety, Good Regulator & feedback homeostasis"]
    P --> A0
    A1["○ understudied: Physical self-modification & hardware vulnerability"]
    P --> A1
    B0["Pattern Physics, Spatial Worlds & Embodied Control (stub)"]
    P -.-> B0
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Requisite Variety, Good Regulator & feedback homeostasis** (`variety-and-good-regulator`) | `◌ unexplored` | **P1** | Only small discrete deadline/cache bridges and 1D scalar RestoringDrift / CorrectionBasin. | Zero formalization of Ashby's Law of Requisite Variety (exact & noisy/MI), Conant-Ashby Good Regulator (+ sharp failure modes under partial observability), or Lyapunov/control-barrier stability. |
| **Physical self-modification & hardware vulnerability** (`mutable-embedded-code`) | `○ understudied` | **P1** | ControlShift (writable transition tables as plant state), OriginalJudge (abstract judge chains), ProvenanceBond (economic bonds), Patterns/Record (copy costs). | Embedded.code_fixed keeps agent code immutable; no unified model where an embedded agent's own physical implementation can be corrupted, overwritten, or self-modified inside a noisy world. |

## 3. Cross-Pillar Bridges

- **↔ [`patterns-physics`](patterns-physics.md)** (`P1` · `stub`) — Anchors: [Control.lean](../../../Rati/Bridge/Control.lean)
  - *Question:* How do spatial locality, operational factorization, noise-tolerant approximate boundaries, feedback stability, and physical self-modification fit into one embedded-agent theory?
  - *Next:* Unify Patterns/World + Physics/ControlDecomposition + Cartesian/Structure (rectangular Chu frames), replace "one brain everywhere" with distributed private-sensor parts, prove approximate erasure vs k*eps leakage, and formalize Ashby Requisite Variety, Good Regulator, and mutable-code cybernetics.

## 4. Verified Headline Theorems

- [`MarketOrder.forced_iff`](../../../Rati/Bridge/MarketOrder.lean#L92) (`reach: broad`, `scope: finite`) — Every unrestricted logical inductor eventually ranks A over B on a cell iff A weakly dominates B everywhere and strictly somewhere.
- [`ProgramChoice.cost_iff`](../../../Rati/Bridge/ProgramChoice.lean#L149) (`reach: example`, `scope: finite`) — Exact cost threshold c < min(q/2, (1-q)/4) for PrudentBot to beat fixed moves in Prisoner's Dilemma.

## 5. Relevant Frontiers

- **`p1-embodied-physics-cybernetics`** (`P1` · `open` · owner: unassigned) — Unified embodied physics, approximate boundaries & formal cybernetics
  - *Done when:* (1) Unification of Patterns/World + Physics/ControlDecomposition + Cartesian/Structure (fixing "one brain everywhere") + executing PATTERN_PHYSICS_AUDIT.md cleanup; (2) quantitative approximate-erasure theorem (erasure rate vs k*eps leakage, solving near_views_cancel); (3) clean formal Cybernetics core (Requisite Variety, Good Regulator + failure modes, Lyapunov/homeostatic stability, mutable embedded code).
  - *Anti-goals:* Do not build brute-force finite checkers or exact-only deterministic toy circuits.
