# Cartesian Frames & Counterfactuals (`cartesian-counterfactual`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `foundational` · **Core:** 21 files (10,396 L, avg 495 L/file) · **Sprawl:** 0 files (cap 0)

**Summary:** Arbitrary-Type Chu(W) linear logic (*-autonomous structure, subagent decomposition, rectangular frame characterization); unified finite Q policy-level decision theory (UDT 1.1/1.0/TDT/CDT/EDT) and finite Q sa-measures (InfraBayesian); Belnap-Dunn 4-valued paraconsistent wire-dependency graphs (RelCloth) compiled to bargaining and finite memory/sensing bounds.

**Main gaps:** Infinite/Polish-space Kosoy infra-measures; stochastic/continuous Chu frames; unifying Cartesian/Structure rectangular frames with Physics/ControlDecomposition and Patterns/World; bridging RelCloth to Modal provability, Logical Induction counterfactuals, and NullSites.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Cartesian Frames & Counterfactuals"]
    A0["● solid: Chu(W) frames & finite Q Infra-Bayesianism"]
    P --> A0
    A1["○ understudied: Wire-graph counterfactuals <-> Modal / LI / NullSites"]
    P --> A1
    B0["Modal Logic, Provability & Bounded Lob (none)"]
    P -.-> B0
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Wire-graph counterfactuals <-> Modal / LI / NullSites** (`counterfactual-bridges`) | `○ understudied` | **P2** | Finite Belnap-Dunn RelCloth compiled to ROSE bargaining and finite decision memory. | Zero formal connection to Modal provability, LogicalInduction/ChoiceSite, or Math/NullSites wobble-site limits despite studying the exact same dilemmas. |
| **Chu(W) frames & finite Q Infra-Bayesianism** (`chu-and-infra`) | `● solid` | **P2** | Arbitrary-Type Chu(W), *-autonomous ops, subagents, rectangular fiber-product characterization, unified 5-way DT separation, finite Q sa-measures & Nirvana theorems. | Strictly finite Q sa-measures (no Polish-space / localic infra-measures) and disconnected from Physics/ControlDecomposition & Patterns/World. |

## 3. Cross-Pillar Bridges

- **↔ [`modal`](modal.md)** (`P2` · `none`) — Anchors: *(none)*
  - *Question:* How do paraconsistent wire-dependency counterfactuals (RelCloth) relate to provability logic, bounded Lob, and probability-zero wobble sites?
  - *Next:* Translate Modal/Decision, LogicalInduction/ChoiceSite, and Cartesian/Dilemmas into RelCloth and characterize where wire-cutting agrees with vs diverges from wobble-site limits.

## 4. Verified Headline Theorems

- [`isRectangular_iff_fiber_product`](../../../Rati/Cartesian/Structure.lean#L65) (`reach: broad`, `scope: general`) — Exact fiber-product characterization of rectangular Chu(W) frames with full *-autonomous closure.
- [`subagent_iff_exists_mul_add`](../../../Rati/Cartesian/Subagents.lean#L563) (`reach: broad`, `scope: general`) — Every Cartesian subagent factors into a multiplicative narrowing and an additive commitment.
- [`decision_theory_five_way_separation`](../../../Rati/Cartesian/Dilemmas.lean#L1085) (`reach: example`, `scope: finite`) — Single SCM benchmark separating EDT, CDT, TDT, UDT 1.0, and UDT 1.1.
- [`fiveTen_kills_spurious_proof`](../../../Rati/Counterfactual/Decision.lean#L111) (`reach: example`, `scope: finite`) — Cutting only the relevant wire dependency in RelCloth avoids the 5-and-10 spurious proof paradox.

## 5. Relevant Frontiers

- **`p1-embodied-physics-cybernetics`** (`P1` · `open` · owner: unassigned) — Unified embodied physics, approximate boundaries & formal cybernetics
  - *Done when:* (1) Unification of Patterns/World + Physics/ControlDecomposition + Cartesian/Structure (fixing "one brain everywhere") + executing PATTERN_PHYSICS_AUDIT.md cleanup; (2) quantitative approximate-erasure theorem (erasure rate vs k*eps leakage, solving near_views_cancel); (3) clean formal Cybernetics core (Requisite Variety, Good Regulator + failure modes, Lyapunov/homeostatic stability, mutable embedded code).
  - *Anti-goals:* Do not build brute-force finite checkers or exact-only deterministic toy circuits.
