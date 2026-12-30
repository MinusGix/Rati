# Statistical Learning Foundations (`learning`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P2` · **Status:** `active` · **Core:** 8 files (5,767 L, avg 721 L/file) · **Sprawl:** 87 files (cap 87)

**Summary:** Clean Core 8 Pillar I modules (5.8K lines, avg 721 L/file): channels, Blackwell garbling, KL/MI/DPI, finite-sample IID bounds, confounding chain rule, Pinsker/Le Cam/Fano, Armstrong-Mindermann NFL & BMA, adaptive Lindley BOED, and out-of-support non-realizable BMA — plus 87 live transitive helper files (539 dead helpers pruned; 0 import split-brain).

**Main gaps:** Consolidating the remaining 87 small transitive helper files (deficiency, empirical frequency, storage) into cohesive modules; multi-step adaptive probing trees (depth-T Lindley chain rule).

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Statistical Learning Foundations"]
    A0["● solid: Statistical channels, minimax & non-realizable BMA"]
    P --> A0
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Statistical channels, minimax & non-realizable BMA** (`channels-and-minimax`) | `● solid` | **P2** | Core 8 cohesive Pillar I modules + 87 live helper deps covering Blackwell deficiency, Le Cam/Fano, NFL, BMA, 2-step BOED. | Depth-T adaptive probing trees and consolidating the 87 small helper files. |

## 4. Verified Headline Theorems

- [`nfl_posterior_eq_prior`](../../../Rati/Learning/RobustInference.lean#L149) (`reach: broad`, `scope: finite`) — Armstrong-Mindermann NFL: without planning assumptions, behavior reveals zero information about reward.
- [`bma_nonrealizable_oracle_projection`](../../../Rati/Learning/NonRealizable.lean#L273) (`reach: broad`, `scope: finite`) — Out-of-support BMA achieves near-best oracle performance plus a channel-KL misspecification penalty.
- [`adaptive_mutualInfo_eq`](../../../Rati/Learning/ActiveProbing.lean#L237) (`reach: broad`, `scope: finite`) — Exact Lindley BOED chain rule for two-step adaptive sequential probing.

## 6. Pruning History & Queue

- **`learning-split-brain`** (`done`, ~571 files) — Archived at archive/pre-prune-2026-12-29; all remaining Learning and Math files wired cleanly into Rati.lean.
