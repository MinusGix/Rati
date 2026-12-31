# Shared Pure-Math & Probability-Zero Foundations (`math-shared`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P2` · **Status:** `foundational` · **Core:** 14 files (5,835 L, avg 417 L/file) · **Sprawl:** 11 files (cap 11)

**Summary:** Core R-free math infrastructure (finite/compact extrema, Boolean-lattice Mobius inversion, ordered-field ramps & Kelly divergence, constructive d-dimensional Sperner/Brouwer over Q, exact rational Farkas/Minimax/Stiemke) plus probability-zero conditioning, wobble sites, Borel-paradox clocks, and finite-alphabet de Finetti's theorem — plus 11 live helper files.

**Main gaps:** Pointfree/localic probability bridge (LocaleLean + NullSites/NullMixture + Infra-Bayesian lower previsions); consolidating remaining 11 small helpers.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Shared Pure-Math & Probability-Zero Foundations"]
    A0["◐ thin: Probability-zero conditioning & pointfree / localic probability"]
    P --> A0
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Probability-zero conditioning & pointfree / localic probability** (`null-and-localic-probability`) | `◐ thin` | **P2** | NullSites (wobble-site limits), NullBelief/NullExistence/NullRecords (Borel clocks, finite-null vacuity), NullMixture (finite-alphabet de Finetti). | No localic/sublocale valuation bridge (LocaleLean) uniting Simpson randomness sublocales with Walley/Infra-Bayesian lower previsions. |

## 4. Verified Headline Theorems

- [`sum_powerset_subsetMobius`](../../../Rati/Math/Mobius.lean#L154) (`reach: broad`, `scope: general`) — Boolean-lattice subset Mobius inversion over any commutative ring.
- [`prod_one_add_unbounded_of_sum_unbounded`](../../../Rati/Math/OrderedField.lean#L198) (`reach: broad`, `scope: general`) — Purely algebraic ordered-field Kelly product divergence without R, log, or exp.
- [`RationalMinimax.rational_minimax`](../../../Rati/Math/RationalMinimax.lean#L251) (`reach: broad`, `scope: finite`) — Exact zero-gap rational Farkas and minimax theorem over Q without R.
- [`law_only_is_ignorant`](../../../Rati/Math/NullSites.lean#L44) (`reach: broad`, `scope: finite`) — Any merging-invariant rule assigning null-event beliefs from the probability law alone returns total ignorance.
- [`NullMixture.exchangeable_eq_mix`](../../../Rati/Math/NullMixture.lean#L219) (`reach: broad`, `scope: general`) — Finite-alphabet de Finetti theorem: every exchangeable process on N -> a is a mixture of i.i.d. coins.
