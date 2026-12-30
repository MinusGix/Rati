# Modal Logic, Provability & Bounded Lob (`modal`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P2` · **Status:** `foundational` · **Core:** 24 files (13,581 L, avg 566 L/file) · **Sprawl:** 0 files (cap 0)

**Summary:** Heyting (iGL) and Boolean (GL) provability algebras; arbitrary multi-variable Sambin-De Jongh fixed points with kernel-reducible compiler; N-player Modal Folk Theorem; unquotiented intensional resource-graded Bounded Lob & sharp cooperation phase transitions; Kripke/iGL models; FinCofin initiality & letterless Boolos/Solovay completeness; Japaridze polymodal GLP & Beklemishev worm calculus; Lindenbaum quotient collapse; full bridges to Logical Induction, Payor's Lemma, and Bargaining.

**Main gaps:** Arithmetical self-reference derived from PA/Godel numbering/Kleene recursion (DiagForm bakes guarded .fix into syntax); full propositional Solovay completeness; real proof-complexity bounds; bridge to Counterfactual.RelCloth.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Modal Logic, Provability & Bounded Lob"]
    A0["● solid: Provability algebras, GLP worms & intensional Bounded Lob"]
    P --> A0
    B0["Cartesian Frames & Counterfactuals (none)"]
    P -.-> B0
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Provability algebras, GLP worms & intensional Bounded Lob** (`provability-and-bounded-lob`) | `● solid` | **P2** | Full iGL/GL/GLP fixed-point compilers, Beklemishev worms, intensional Bounded Lob, Kripke/FinCofin semantics, and all 5 bridges to LI/Bargaining. | Guarded self-reference is syntactic rather than derived from PA/Godel numbering; only letterless Solovay completeness. |

## 3. Cross-Pillar Bridges

- **↔ [`cartesian-counterfactual`](cartesian-counterfactual.md)** (`P2` · `none`) — Anchors: *(none)*
  - *Question:* How do paraconsistent wire-dependency counterfactuals (RelCloth) relate to provability logic, bounded Lob, and probability-zero wobble sites?
  - *Next:* Translate Modal/Decision, LogicalInduction/ChoiceSite, and Cartesian/Dilemmas into RelCloth and characterize where wire-cutting agrees with vs diverges from wobble-site limits.

## 4. Verified Headline Theorems

- [`eval_sambinDeJonghMulti`](../../../Rati/Modal/MultiFixedPoint.lean#L1304) (`reach: broad`, `scope: general`) — Explicit simultaneous multi-variable fixed points over arbitrary Heyting provability algebras (iGL/GL).
- [`intensional_bounded_lob`](../../../Rati/Modal/IntensionalBoundedLob.lean#L199) (`reach: broad`, `scope: general`) — Resource-graded Bounded Lob with exact verification and overhead thresholds in unquotiented proof systems.
- [`quotient_collapses_proof_cost`](../../../Rati/Modal/QuotientBridge.lean#L691) (`reach: example`, `scope: general`) — Lindenbaum quotienting collapses distinct syntactic proof costs (1 vs 5) into identical elements.
- [`glp_kripke_incompleteness`](../../../Rati/Modal/PolymodalGLP.lean#L186) (`reach: broad`, `scope: general`) — Formal Kripke incompleteness of Japaridze's polymodal provability logic GLP.
- [`rose_modal_folk_realizable_and_achieved`](../../../Rati/Modal/BargainingBridge.lean#L130) (`reach: model`, `scope: finite`) — N-player ROSE outcomes are realizable as side-payment modal Folk-theorem equilibria.
- [`capability_inversion_fairBot_vs_fiveTen`](../../../Rati/Modal/BoundedDecision.lean#L265) (`reach: example`, `scope: finite`) — Increasing proof budget flips FairBot to cooperation while pushing naive 5-and-10 into the spurious-proof trap.
