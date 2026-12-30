# Can a prover generate the lemma worth buying?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Given a statement](LOGICAL_REWRITES.md#finding-the-hints-by-type) · [Reproduce and check](LOGICAL_RESIDUALS.md#reproduce-and-check)

**How much does the first request tell us?** In a block of 20 join problems, the prover discovered four valid rules from earlier declarations. All 20 later proofs used the same one. Establishing all four in advance saved 2.3% after filtering by operation. Establishing only the rule suggested by the first request saved 12.4%. Every route proved the same 20 statements. The [mixed follow-up](#when-the-first-request-is-atypical) reverses that recommendation when the first request is misleading. Both comparisons are exploratory. The rule template and source boundary are supplied. The statement, operation, three hints and proof are generated.

## Before the next statement is visible

Take [the Mathlib lattice file](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/Lattice.lean#L116) up to line 115. Replace the entire remainder with a trivial marker. The [driver](../examples/mined_bounds.py) saves this prefix as part of the evidence. Before Lean opens the plan of future questions, [the generator](../examples/MinedBoundsCore.lean) examines only the earlier theorem **types** in the current file.

For a theorem ending in two independent premises $P \to Q \to C$, propose $C \leftrightarrow (P \land Q)$, preserving the outer binders. Narrow this syntactic guess to a binary relation and an operation with all three [bound roles](LOGICAL_REWRITES.md#finding-the-hints-by-type). In familiar notation the proposed law is

$$
R(x \star y,z) \quad\longleftrightarrow\quad R(x,z) \land R(y,z).
$$

The generator also considers the reversed relation. A matching pattern is a reason to try a proof. It supplies no logical guarantee by itself. The buyer submits every candidate as a fresh theorem with its three primitives passed to `grind`. The kernel must accept the proof without placeholders. The audit compares the checked type to the proposal after renaming universe parameters.

| Prefix | Earlier declarations available up to line | Generated and proved | Which next statement matched exactly? |
| --- | ---: | ---: | --- |
| `Order/Defs/Lattice` | 115 | 4 | `sup_le_iff` |
| `Data/Set/Basic` | 710 | 1 | `Set.union_subset_iff` |
| `Data/Finset/Lattice/Basic` | 268 | 2 | `Finset.union_subset_iff` |

The lattice prefix contains both the class fields and the notation-level lemmas for join and meet. The search finds four distinct bundles, including both presentations. In the other two files the rule is applied to subset, union and intersection. These are checks on closely related representations. The files were chosen because the pattern was plausible, and the cut points were chosen immediately before known statements. Only the first file has a measured later workload.

## What do the hints actually imply?

[BoundConcept](../Rati/Bridge/BoundConcept.lean) makes the assumptions explicit for an arbitrary binary relation and operation on the same type. The three hints say $R(x,x \star y)$, $R(y,x \star y)$ and that any common bound also bounds the combination.

* **Given the hints**, the proposed equivalence holds exactly when transitivity holds on chains that start at either input and go through their combination. There is no need for a total order or global transitivity.
* **Given the equivalence**, the hints follow exactly when the relation is reflexive on outputs of the operation. The [examples](../examples/BoundConcept.lean) show what can fail when either condition is omitted.

An expression $x$ has a profile, the function $z \mapsto R(x,z)$ answering all its bound queries. Under the equivalence, combining two expressions intersects their profiles. A stored record answers every bound question precisely when it distinguishes different profiles. `Rule.answers_iff_future` proves that the same condition suffices for **every finite sequence** of later compositions on either side. This connects the proof to [context learning](../Rati/Condensation/ContextLearning.lean).

Commutativity, associativity and idempotence follow at the level of profiles. They hold for the expressions themselves if profiles distinguish them. For example, when a tree is observed through containment of its set of leaf labels, duplicating a leaf changes the syntax but no future bound answer. Adding a different label can change an answer. This result concerns bound queries. A record used to price a search may still have to preserve differences in proof cost.

## Which proposals repay their cost?

Both routes pay for the same discovery scan. The unassisted route keeps the primitive facts. The advance buyer also proves every proposed equivalence. All later goals start separately from that point. Give `simp` the equality expansion and any purchased lemmas. Allow `grind` to work on the rewritten goal before rolling back, with the corresponding primitive facts. Record the generated constants in every proof, including dependencies through private lemmas.

A pilot using all twelve primitive hints was expensive. The follow-up filter reads the actual goal in the running tactic and uses only groups whose operation occurs in that expression. This filter applies equally to the reference and the buyer. A third policy makes one purchase decision after seeing **only the first requested proposition**, `a ⊔ b = a ↔ b ≤ a`. Its separate request file is opened before the full plan. This buyer pays for the scan, elaborating the request to extract operations, and proving the matching candidate. It never buys again.

Ten repetitions rotate the five actions twice through each position. The first two setups alternate order and finish before the request is revealed. All later attempts share a cap of 200,000 configured heartbeats per command. The table gives the sum of the per-declaration medians in configured heartbeats. Setup is included once in each total.

| When to buy | Hints used on later goals | Setup in run 1 | Total in run 1 | Total in run 2 | Proofs |
| --- | --- | ---: | ---: | ---: | ---: |
| Never | All | 1.53 | 12,839.35 | 12,839.14 | 20 |
| All four in advance | All | 798.36 | 9,965.39 | 9,964.98 | 20 |
| Never | Filtered | 1.53 | 5,582.53 | 5,582.21 | 20 |
| All four in advance | Filtered | 798.36 | 5,452.77 | 5,452.18 | 20 |
| **Matching first request** | **Filtered** | **237.60** | **4,890.82** | **4,890.63** | **20** |

The most important saving comes from keeping irrelevant hints out of the search, even without buying a proof. Against the filtered reference the full purchase saves 129.77 at goal 20. The first-request policy saves 691.72. It is **34.32 behind after one** and **167.85 ahead after two**, then stays ahead through 20. In both runs the first request picked the one generated theorem whose type matched the next declaration. All later paid proofs depended on that theorem alone among the four candidates.

The full purchase is a counterexample to a single break-even count. It first moves ahead at four goals, stays ahead at five, falls behind at six and seven, then stays ahead from eight. A uniform stopping point from 1 to 20 gives mean savings of 160.33 for the full purchase and 721.33 for the first-request policy. Both are sensitivity calculations on these fixed prefixes. The [earlier horizon theorem](LOGICAL_REWRITES.md#is-expected-demand-enough) explains why expected length alone cannot generally settle the purchase.

The first request is particularly informative here. All subsequent targets use the same operation. The experiment does not estimate how often this happens elsewhere. The follow-up below varies the order at fixed demand.

## When the first request is atypical

The next [Lean replay](../examples/MixedDemand.lean) closes the section containing the original join variables and puts the class assumptions in each request. The same prefix can now serve either operation. The [driver](../examples/mixed_demand.py) transcribes the 20 dual meet questions generated by Mathlib's `to_dual`, including the reordered binders. Lean checks **every** requested type and successful proof against the original declarations at the end of the file. The join-only control is measured again with the new headers.

At each mixture, take the first $j$ join statements and the first $20-j$ meet statements in source order. Alternate while both remain. Swap only the first two requests for the paired comparison. Every policy completes the current request before the runner reads another. Each retains only the helpers it has bought. Eight repetitions rotate every policy through each position. Sum the median opening cost and the per-request medians, including observation, purchase and proof search. All eight plans solved every request in both runs.

* Five plans commit before the first request. They pass, buy the whole library, buy just one of the two notation rules, or buy both. The notation controls are given the operation names `Max.max` and `Min.min`. They test the value of knowing the likely vocabulary in advance.
* **First** buys what the first request needs. **Each** inspects requests until every candidate has been tried and buys each new match before search. The two class-field forms never appear in these lattice statements, so this second policy inspects all 20. **After** uses the operation filter's observation from the attempted proof. It can exploit a purchase only on later goals and pays even for a first use on the last goal.

The entries are percent work saved against filtered primitives in run 1. Negative values mean buying cost more. The second run kept the same proofs, decisions, dependency lists and signs.

| Join / meet counts | First | All four | Join only | Meet only | Both notation rules | First request | Each operation | After use |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 / 0 | Join | 2.43 | 12.59 | −3.98 | 8.58 | 12.42 | 8.20 | 8.97 |
| 19 / 1 | Join | 7.37 | 13.98 | −0.38 | 13.57 | 13.81 | 9.19 | 6.27 |
| 19 / 1 | Meet | 7.36 | 13.98 | −0.38 | 13.57 | **−0.62** | 9.18 | 6.27 |
| 10 / 10 | Join | 26.94 | 16.49 | 17.04 | **33.48** | 16.32 | 28.89 | 25.77 |
| 10 / 10 | Meet | 26.94 | 16.50 | 17.04 | **33.48** | 16.80 | 28.89 | 25.77 |
| 1 / 19 | Join | 2.19 | −0.40 | 8.77 | 8.33 | **−0.57** | 3.39 | 1.11 |
| 1 / 19 | Meet | 2.19 | −0.40 | 8.78 | 8.33 | 8.55 | 3.40 | 1.11 |
| 0 / 20 | Meet | −2.32 | −3.98 | 7.77 | 3.75 | 7.54 | 2.75 | 4.19 |

The comparison across the two orders in each row pair holds the entire multiset fixed. Across different mixtures, changing the lengths also changes which statements are included. For example, the 10 / 10 block contains early, comparatively cheap-to-rewrite identities twice in dual form. Its high saving does not show that balanced demand is intrinsically easier.

### A concrete structure where buying loses

Freeze [Finset before line 269](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Basic.lean#L269). Skip the two generated equivalences and take all eight remaining statements. Seven mention intersection and one mentions union. Swap the first and seventh requests to put the rare one first. All actions solve all eight. The best purchase, intersection alone, costs **8.1% more** in both orders. Four proofs use it. Buying for the first request costs 8.7% extra with intersection first and 10.6% with union first. This file already has a richer library. The experiment establishes a cost reversal here, with the same filter and acquisition mechanism. It cannot separate the effect of that library from differences in the statements.

## What is a demand signal worth?

[DemandSignal](../Rati/Bridge/DemandSignal.lean) allows a finite distribution on workloads and any finite nonempty menu of plans. A plan may include multiple purchases. Score it on an observation by summing its utility times the probability of each workload that gives that observation. A signal improves on every fixed plan exactly when every fixed plan is beaten on some observation. Merging observations loses nothing exactly when each merged group has a common maximizing plan. Ties and zero-probability observations are included. The theorem `worth_iff` gives the exact observation fee the best conditional response can afford.

In the [small example](../examples/DemandSignal.lean), each of two independent requests can use either helper with equal probability. A helper earns ten on any positive number of uses. At setup price $p$ per helper and observation fee $c≥0$, looking at the first request is strictly worth paying for exactly when $5+c < p < 10-c$. At $p=4$, buying both already earns seven in expectation. Seeing the first request adds nothing. Knowing both requests would raise the expectation to nine.

### The measured break-even points

Use only the four skewed streams above. Suppose either operation is equally likely to have 19 requests. Conditional on either majority, the first operation agrees with it with probability $q$ between ½ and 1. This is a sensitivity calculation. No data here estimate $q$.

[Lean checks three claims](../examples/DemandReceipts.lean) using the 24 measured entries in run 1. The [receipt check](../examples/mixed_demand.py) matches those inputs to the raw logs.

1. Buying both notation rules is optimal throughout among the five fixed plans.
2. A **free** observation followed by an optimal choice among those plans first improves on that commitment when $q > 486712/509418$, about **95.54%**. The first change occurs for an opening join. An opening meet still favors buying both until about 96.86%.
3. The **actual first-request policy** buys only the observed operation and pays to read it. It beats the best fixed plan when $q > 1278980/1304561$, about **98.04%**. It saves 13.54 or 12.04 configured heartbeats on a correct forecast, and loses 783.00 or 495.98 on a wrong one. The two majorities receive equal weight.

Run 2 gives 95.55% and 98.03% for the two main thresholds. Across the sixteen individual repetitions the paid threshold ranges from 98.00% to 98.09%. The gap between free and paid combines the cost of inspection with a restriction on the choice of action. These are replays of related statements at selected cut points. On [172 chronological requests across 13 files](LOGICAL_ACQUISITION.md#do-generated-rules-earn-their-cost), adding generated hints to the scanned search gave no additional proof. [Five unsuccessful establishment attempts](LOGICAL_ACQUISITION.md#what-failed-in-the-generator) were nevertheless valid proposals. The [exact information requirement](LOGICAL_ACTIVATION.md#a-minimal-record-for-all-trigger-prices) distinguishes the prices needed for a single decision from those needed to price every trigger.
