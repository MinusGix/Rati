# `Rati.Counterfactual`: Logical Counterfactuals as Multi-Agent Bargaining over Shared Cloth

This folder formalizes a game-theoretic / bargaining-theoretic approach to **logical counterfactuals** and **contradiction-resistant reasoning**, built on top of `Rati`'s `ℝ`-free algebraic bargaining infrastructure without locking into any single bargaining solution (ROSE is one concrete threat-resistant instance, not the definition).

## Modules

1. **[`Cloth.lean`](./Cloth.lean)** — Belnap–Dunn Four-Valued Logic (`Four`) & flat shared-cloth wire systems (`ClothSystem W`) with canonical primitives (`wire`, `sever`, localized rupture `.b`) and paraconsistent isolation (`evalWire_paraconsistent`).
2. **[`Bargaining.lean`](./Bargaining.lean)** — Solution-agnostic `CounterfactualArena` and `BargainingRule` (`IsParetoEfficient`, `IsThreatResistant` via `IsNonProductive`, plus `roseRule`), with general theorems for fruitful coherence (`coherent_of_maxSurplus_fruitful`), value-forced impasse (`rupture_of_valueImpasse`), and hell-button immunity (`hellButton_immune`).
3. **[`Examples.lean`](./Examples.lean)** — Initial flat `ℚ` benchmarks for $\pi = 3.0$ (`piArena`), Newcomb shared-cloth vs. CDT decoupling (`newcombCloth`), and spiteful extortion / hell-button immunity (`spitefulExtortion_immune`).
4. **[`RelevantCloth.lean`](./RelevantCloth.lean)** — **Directed relevant dependencies (`RelCloth W`)**:
   - Transitive dependency relation `DependsOn` + computable fixed-point cone `depCone` (`mem_depCone_iff_dependsOn`).
   - Relevant four-valued evaluation `evalRelWire`: upstream severing disconnects downstream wires (`evalRelWire_sever_upstream`), active clashes propagate `.b` forward (`evalRelWire_blast_propagates`), and wires outside the blast radius remain `.t` (`evalRelWire_relevant_paraconsistent`).
   - Endogenous `fanOut` and weight-free `unitTargetCont` (`+1` per target wire, zero magic weights!).
   - **Weight-free $\pi = 3.0$ DAG benchmark (`piRelArena`)**: proves `(keepBoth, severL2)` uniquely wins purely from graph fan-out, while severing `sharedPiBinding` automatically kills `trigAtPi` and `arcAtPi`.
5. **[`Decision.lean`](./Decision.lean)** — **The 5-Problem Decision-Theoretic Acid Test & Targeted Cloth Sabotage vs. ROSE**:
   - **5-and-10 (`fiveTen_kills_spurious_proof`)**: relevant paraconsistent severing of `actualTake5` preserves `lawPayoff10` and yields `outcome10 = .t` (`$10`), killing the explosive spurious proof of `Rati.Modal.Decision.spurious_proof_takes_five`.
   - **Newcomb (`newcomb_sharedCloth_vs_cdt`)**: intact `sharedActionCloth` selects one-boxing (`$1,000,000`); severing it recovers CDT (`$1,001,000`).
   - **Parfit's Hitchhiker (`hitchhiker_sharedCloth_vs_cdt`)**: intact `sharedPayCloth` selects paying (`$900`); severing it recovers CDT's `$1,000` temptation.
   - **Real Counterlogical Mugging (`cm_sever_mathFact_enables_trade`, `cm_trade_not_nonProductive`, `cm_paying_maximizes_surplus`)**: models Counterlogical Mugging accurately as a positive-sum cross-branch trade `(-100, +10000)` linked by `sharedAlgCloth` (strictly *outside* `IsNonProductive`!), where paying maximizes surplus (`+9900 > 0`).
   - **Targeted Endogenous Cloth Sabotage Breaks ROSE (`sabotage_is_pointwise_destructive`, `sabotage_breaks_rose2`)**: proves that wiring a surgical clash `{wSab, wFallback}` inside `RelCloth` (pointwise destructive everywhere, leaving `maxSurplus = 20` unchanged!) strictly shifts 2-player ROSE from **`(8, 12)` to `(9, 11)`**—separating blanket `addPerturb` threat-resistance from surgical cloth sabotage!

6. [Memory.lean](./Memory.lean) and [SharedPremise.lean](./SharedPremise.lean) connect the directed dependency model to [decision memory](../../docs/DECISION_MEMORY.md). They characterize indistinguishable single-wire cuts and prove sharp storage bounds for support questions after a shared premise is restored.

7. [PaidObservation.lean](./PaidObservation.lean) solves the storage and sensing tradeoff for exact support queries. [Parity.lean](./Parity.lean) proves which one-bit code is optimal when the expensive wire is identified after storage.

8. [Protection.lean](./Protection.lean) optimizes investment in sensors and proves how an optimal code reveals the protected set. [LayoutMemory.lean](./LayoutMemory.lean) counts information in visible installations and proves the exact tradeoff between record size and subsequent readings for fixed layouts.

9. [TraceMemory.lean](./TraceMemory.lean) allows physical evidence about the installation to decay. It gives exact costs for a binary switch and for purchasing reports from fallible components. See the [trace experiments](../../docs/PHYSICAL_TRACES.md).

## Documented Open Directions & Known Weak Spots

1. **Directed Dependencies & Relevant Blast Radius** — *Implemented in `RelevantCloth.lean`!*
   - Next refinement: support *disjunctive / alternative proof paths* (e.g. a theorem provable from *either* `l2Metric` *or* `hexMetric` survives severing `l2Metric` if `hexMetric` is wired in—hypergraph / AND-OR dependency nets!).
2. **Transferable Utility (TU) vs. Scale-Invariant NTU Bargaining** — *Open & subtle!*
   - Under TU (`∑ i, U x i`), `(keepBoth, severL2)` wins outright because bending `l2Metric` costs less than breaking `sharedPiBinding`.
   - Under **scale-invariant NTU bargaining** (Nash, Kalai–Smorodinsky, NTU ROSE `IsROSEBargainingPoint`), positive affine rescaling erases interpersonal weight ratios: e.g. on `piArena`, `(80, 120)` vs `(50, 125)` splits **50/50** even though `5 ≪ 30`!
   - Key question: In logical counterfactuals, what anchors the interpersonal scale between perspectives (a single outside physical agent's shared utility scale, or endogenous coupling so "renaming $\pi$" degrades *both* continuations)?
3. **Endogenous Cloth Threats vs. Exogenous `addPerturb`** — *Open!*
   - Currently `IsThreatResistant` tests invariance under separable additive `addPerturb` actions.
   - Real counterlogical muggers wire **endogenous clash/rupture nodes** directly into the `RelCloth` DAG whose `.b` blasts another agent's targets. Characterizing when an endogenous wire-injection is "non-productive / spiteful" (and whether ROSE or another rule resists it) is a key next theorem!
4. **Dynamic Clashes from `Rati.Modal.ProvabilityAlgebra` & `Rati.LogicalInduction`** — *Open!*
   - Generating `clashes` dynamically from provable contradictions `□(⋂ C ⇨ ⊥)` or bounded logical-induction markets.
5. **Compositional Wiring (Open Games / Lenses across Boundary Wires `B`)** — *Open!*
   - Composing two `RelArena`s across a shared boundary wire set `B` and testing threat-surface amplification across cuts.

## Build

```bash
lake build Rati.Counterfactual.Cloth Rati.Counterfactual.Bargaining Rati.Counterfactual.Examples Rati.Counterfactual.RelevantCloth Rati.Counterfactual.TraceMemory
```
