# When can a reasoner forget a counterfactual?

A common premise has disappeared from a proof. Some of its conclusions still have their own derivations written down, but none have support while the premise is missing. You have room to save a short message about what survived. Later, someone will ask about one of the conclusions.

**How long must the message be?** If the only possible further changes are deletions, zero bits suffice. Allow the common premise to be restored, and the answer jumps to one bit per conclusion. Even after the task fixes the minimum length, several incompatible ways of grouping the possible histories can work equally well.

Run the checked examples for [free evidence](../examples/DecisionMemory.lean), [paid observation](../examples/PaidObservation.lean) and [protection](../examples/Protection.lean) from the project root.

```sh
lake build Rati.Physics Rati.Counterfactual.TraceMemory
lake env lean examples/DecisionMemory.lean
lake env lean examples/PaidObservation.lean
lake env lean examples/Protection.lean
lake env lean examples/Traces.lean
```

## The information available at decision time

[Temporal compression](TEMPORAL_COMPRESSION.md) applies this setup to preferences. A query specifies a possible sequence of intervening events and two future plans. This gives the exact state cost of updating a ranking one event at a time.

[DecisionMemory.lean](../Rati/Physics/DecisionMemory.lean) separates three stages.

1. An encoder sees a context $e$ and writes a message $m(e)$.
2. A query $q$ arrives with a local observation $o(q,e)$.
3. A decoder uses the message, query and observation to choose an acceptable answer.

Both functions are deterministic and must work for every context and query. We count the message alphabet. The encoder may inspect the whole context, and observation, code size and computation time are uncharged. The general existence proofs allow classical choice. The examples give concrete finite encodings.

A message induces a partition of contexts. A **minimum** encoding uses the fewest messages. A **coarsest** encoding merges every pair that any working encoding can merge. A minimum need not be coarsest.

## Two optimal ways of carving up the same histories

Take two conclusions, left and right. Later the decoder gets to inspect the left wire. Its query may concern either conclusion after the common premise is restored.

| Surviving wires | Later observation | Message A, right survives | Message B, exactly one survives |
|---|---:|---:|---:|
| Neither | 0 | 0 | 0 |
| Left | 1 | 0 | 1 |
| Right | 0 | 1 | 1 |
| Both | 1 | 1 | 0 |

Both encodings use one bit. With message B, take the exclusive-or of the message and the observation to recover the right bit. Either way, a single fixed decoder can answer both queries. Zero bits would confuse “neither” with “right”.

Message A can merge “neither” with “left”. Message B can merge “left” with “right”. Any partition that did both would also merge “neither” with “right”, which is impossible. A new observation saved a bit and removed the unique coarsest partition that existed when all answers had to come from memory alone.

### The general criterion for exact answers

Draw an edge between contexts whenever some query gives the same observation in both but requires different answers. Endpoints must receive different messages. Conversely, if every edge has differently labeled endpoints, the query, observation and label agree on a unique answer wherever the record occurs.

* `fits_iff_colorable` proves that fitting into $n$ message states is equivalent to coloring this graph with at most $n$ colors.
* `coarsest_predict_iff` proves that a coarsest encoding exists exactly when compatibility is transitive. Without later evidence, compatibility reduces to equality of [experiment responses](PATTERN_PHYSICS.md#the-interface), which is transitive.
* `realize_graph` shows that any simple graph can arise even with one observation bit and one answer bit. Let a query name an ordered edge. The observation says whether the context is either endpoint. The question asks whether it is the first endpoint. Only the two endpoints conflict on this query.

This also explains a feature of the [two-echo updater](PATTERN_PHYSICS.md#how-much-of-the-unseen-branch-must-survive). In [BranchConcepts.lean](../Rati/Physics/BranchConcepts.lean), the context is a row of old replies, the query is the observed echo, and the decoder can read the old reply at that echo. If the unseen reply ever changes the required revision, two rows conflict. A third row can differ from both at each echo because there are three reply symbols. The later observation separates that third row from either of the first two. **A coarsest grouping of complete rows exists exactly when the unseen branch never matters.** This is consistent with the earlier sharp size bounds.

## What a repair can reveal

[Memory.lean](../Rati/Counterfactual/Memory.lean) uses the existing [directed dependency model](../Rati/Counterfactual/RelevantCloth.lean). A wire has support when it and every upstream premise remain present. A supported wire can still participate in a clash. These results track support alone.

| Allowed experiment | What must be distinguished? |
|---|---|
| Remove one unknown wire from an intact network, then query any wire | Two removals have identical responses exactly when the two removed wires depend on each other, including transitively. This gives the strongly connected components. |
| Begin with any surviving set and allow further deletions | The current support answers suffice for every future deletion query, even for adaptive choices with reset. |
| Allow arbitrary restorations | Every surviving set must remain distinguishable. Restore all wires except the queried one to test whether it was originally present. |

[SharedPremise.lean](../Rati/Counterfactual/SharedPremise.lean) shows how large the difference can be even in an acyclic network. The root is missing and the $n$ other wires depend directly on it. Allowing just **one fixed repair** makes all $2^n$ surviving sets distinguishable. If a fixed set of $r$ conclusion wires can be inspected later, saving the other $n-r$ bits is exactly optimal. When at least one wire is visible and at least one is hidden, there is no coarsest encoding.

## Several acceptable answers change the problem

If the encoder sees growing evidence about the context, a [group test](CONDENSATION_RECORDS.md#what-if-a-question-comes-with-a-fresh-observation) replaces the test on a single storage cell. The [Lean bridge](../Rati/Bridge/LearnedMemory.lean) proves that the two criteria coincide on a fixed deterministic record.

Suppose exactly one of three conclusion wires is missing. After the root is restored, the decoder may name **any** supported conclusion.

| Missing wire | Acceptable answers |
|---|---|
| 0 | 1, 2 |
| 1 | 0, 2 |
| 2 | 0, 1 |

Every pair shares an answer. All three together share none. One bit suffices for arbitrarily many wires, provided there are at least two. Record whether wire zero was missing. If so, name wire one. Otherwise name wire zero.

The general test is a common acceptable answer for every group with the same message, query and observation. `works_iff_no_obstruction` proves that a failed encoding has a witness containing at most one context per available answer. For $n$ possible missing wires, every proper subset admits a common answer, so all $n$ contexts can be necessary. Even a transitive pairwise compatibility relation can therefore miss the obstruction.

## Paying for observations

Suppose the circuit must answer four questions about the left wire and one about the right. A reading costs one unit on the left and two on the right. Retaining one bit through the whole workload costs three units. All five trials start from the same stored message and the same surviving set. Each trial gets a fresh opportunity to inspect the wires, and its readings are discarded afterward.

| When can it read? | Optimal strategy | Total cost |
|---|---|---:|
| After learning the question | Store the left bit. Buy one right reading when asked about the right. | $3+2=5$ |
| Before learning the question | Store both bits. Either missing bit would need to be checked on every trial. | $3+3=6$ |

The [executable example](../examples/PaidObservation.lean) checks the costs on every surviving set. [PaidObservation.lean](../Rati/Counterfactual/PaidObservation.lean) proves optimality for any finite number of wires, even if the circuit can encode arbitrary functions of their joint state and choose each reading in light of previous replies.

### Fixed prices

Write $r$ for the rent per bit, $p_i$ for the reading price, $w_i$ for the number of queries about wire $i$, and $W=\sum_i w_i$. These are nonnegative integers. The encoder can see the entire surviving set and has at most $2^b$ message states for $b$ rented bits. We minimize the worst total charge over all surviving sets, including $br$ for storage. Every answer must be exact, even on queries assigned zero weight. Internal computation is free. Sensing before the question must leave enough information to answer any question on that trial.

| Order | Minimum worst total charge | Lower bound and attaining strategy |
|---|---|---|
| Query, then sense | $\sum_i \min(r,w_i p_i)$ | `late_lower`, `late_attained`, `fetch_exact` |
| Sense, then query | $\sum_i \min(r,W p_i)$ | `early_lower`, `early_attained`, `recover_exact` |

Store each wire whose reading bill meets or exceeds rent. The message is a subset of the retained coordinates, so `cache_capacity` gives exactly one bit per retained coordinate. Ties can go either way.

**Why can't a clever joint code beat that?** For $b \le n$, some message leaves at least $2^{n-b}$ surviving sets possible. Consider the case where the question arrives first. Among wires that vary across those sets, choose a cheapest wire $i$. Any exact answer about $i$ must distinguish the actual set from some set with the opposite answer. The decoder must pay for a varying wire, which costs at least $p_i$. Keep the larger half of the possibilities after fixing $i$, and repeat. Each step fixes a fresh wire. The final surviving set witnesses all $n-b$ charges **at once**. The rent covers the other $b$ terms in the bound.

If the question comes later, follow a larger branch of the sensing tree whenever a reading distinguishes possibilities. To recover the full answer table, some path must pay for at least $n-b$ distinct wires. Both arguments charge actual paths in [Sensing.lean](../Rati/Physics/Sensing.lean). They allow repeated readings and adaptive choices.

### When prices change after storage

Now fix the memory at one bit. A known nonempty set $J$ contains the $k$ wires that might become expensive. After storage the circuit learns which one, $i$, costs $n+1$ to read. Every other reading costs one. First ask for the value of $i$.

**The minimum worst reading cost is $k-1$. The only optimal message is the parity of the surviving wires in $J$, up to swapping the two labels.**

| Possible expensive wires | What the optimal bit records | Readings to recover the expensive value |
|---|---|---:|
| Left alone | Left survives | 0 |
| Left or right | Exactly one survives | 1 |
| Any of three | One or three survive | 2 |

Read the other $k-1$ candidate wires and compare their parity with the stored bit. A difference means the expensive wire survived. When $k \ge 2$, the same result holds if the question can concern **any** wire. A cheap requested wire can be read directly within budget.

The uniqueness proof explains why an unrelated wire cannot be folded into the bit for free.

1. Fix a surviving set $S$. Call a wire sensitive if flipping it changes the message. Each candidate must be sensitive. Otherwise two worlds with the same message would differ only on a wire the decoder cannot afford to read.
2. Pick a candidate $i$. Compare the world obtained by flipping $i$ in $S$ with the world obtained by flipping another sensitive wire $j$ instead. Both flips change a Boolean message, so those two worlds send **the same message**. They disagree about $i$ and differ only on $i$ and $j$.
3. On the path from the first world, the decoder must read $j$ for every such alternative. This costs at least the number of sensitive wires minus one. At the optimal budget the sensitive wires must therefore be exactly $J$, at every $S$.
4. Start from the empty set and insert surviving wires one at a time. The bit changes exactly on insertions from $J$. This determines the entire code once its value on the empty set is fixed.

[Parity.lean](../Rati/Counterfactual/Parity.lean) proves the bound (`spike_lower`), construction (`spike_attained`), uniqueness (`spike_unique`) and arbitrary-query characterization (`all_queries_iff`). The [three-wire example](../examples/PaidObservation.lean) also proves that including a third, always cheap wire in the parity makes a one-reading guarantee impossible when only the first two can become expensive.

This gives a small example of a relation becoming useful because of future physical access. With fixed free access to the left wire, raw right and parity both worked. With either wire liable to become expensive, only parity meets the one-reading guarantee. The result depends on the allowed changes, memory limit and exact-answer requirement.

## Investing in future observations

A circuit can pay to protect a sensor while it still has access to the whole world. Later, when its original information is gone, the protected sensor stays cheap. How should it divide the work between its hardware and its memory?

In the [four-wire example](../examples/Protection.lean), the circuit has one memory bit and three installation options. Each reading normally costs one. After installation, one wire is selected for a price increase. Its reading costs five unless protected. The decoder learns which wire was selected and may be asked about any wire. It pays the installation cost plus $w$ times the cost of the readings it actually takes. The goal is to minimize the worst total across all worlds, selections and queries.

| Protection | Installation cost | Optimal stored bit, up to negation | Worst readings | Total at $w=1$ | $w=2$ | $w=3$ | $w=5$ |
|---|---:|---|---:|---:|---:|---:|---:|
| None | 0 | Parity of 0, 1, 2, 3 | 3 | **3** | **6** | 9 | 15 |
| Wire 0 | 2 | Parity of 1, 2, 3 | 2 | 4 | **6** | **8** | 12 |
| Wires 0 and 1 | 6 | Parity of 2, 3 | 1 | 7 | 8 | 9 | **11** |

At weight two, two installations tie. **No single encoder is optimal for both**, even with separate decoders. The first must distinguish the empty world from the world containing only wire 0. The second must merge them.

In fact, for a fixed installation with at least two exposed wires and positive reading weight, the entire protected set can be recovered from an optimal encoder $m$. Wire $i$ is protected exactly when $m(\{i\})=m(\varnothing)$. This test requires access to the encoder on hypothetical inputs. One observed message alone need not identify anything about the layout.

### Hidden installations

Suppose the installer may choose a layout after seeing the surviving set. The decoder receives only the stored bit, the price increase target and the query. A reading returns the requested value. Neither the layout nor the bill is an additional observation.

[Protection.lean](../Rati/Counterfactual/Protection.lean) proves a reduction for any menu of sensor bundles and nonnegative integer installation costs. For at least two wires, a budget is achievable exactly when some single layout $l$ fits it under the following formula, where $k_l$ counts its exposed wires.

$$
C(l) = \operatorname{cost}(l) + w \max(1,k_l-1).
$$

The floor of one matters because the decoder can be asked about any wire. One stored bit cannot answer every question without any readings. For the upper bound, store the parity of the exposed wires and read any cheap target directly.

The surprising part is that **letting the installer tailor a hidden layout to the world cannot improve the worst-case bill**. The proof finds one world that pays at least the displayed cost for its own installation. It never combines the installation charge from one world with the reading charge from another.

Among worlds sharing their bit with another world, take one with the fewest sensitive directions, meaning individual flips that change its bit. A world alone in its message class is sensitive in every direction. If an exposed flip leaves the message unchanged, asking about that wire can force the full price increase. Otherwise every exposed wire is sensitive. Flip one of them. The neighboring world has at least as many sensitive directions, so the parity argument above forces at least $k_l-1$ readings back on the original world's path. See `hidden_lower`, `hidden_iff`, `fixed_unique` and `protected_iff`.

### A visible switch is memory

Now fix a different menu. For two units the circuit must protect either wire 0 or wire 1. Each layout leaves three exposed wires. With the switch hidden and $w=3$, the best total is $2+3\cdot2=8$.

If the switch position is visible for free, the installer can leave information in it.

1. Protect wire 1 if exactly one of wires 0 and 1 survives. Otherwise protect wire 0.
2. Use the memory bit for the parity of wires 2 and 3.
3. Read a cheap target directly. For an expensive target, read its partner and combine that reading with the corresponding parity.

The total falls to **five**. A visible switch and a memory bit provide four records for sixteen worlds, so some query must still require a reading. The [example](../examples/Protection.lean) proves both optima and checks all 256 combinations of world, price increase and query. The improvement relies on the decoder having access to the switch position.

### How far can extra bits go?

For a **fixed** layout with $k$ exposed wires and a positive reading budget $d$ below the price increase, [LayoutMemory.lean](../Rati/Counterfactual/LayoutMemory.lean) proves that $b$ bits suffice exactly when

$$
k \le b(d+1).
$$

Divide the exposed wires into $b$ groups of at most $d+1$ wires each. Store one parity per group. The other members of a group determine its expensive member given the parity. Protected wires always cost just one reading.

[LocalRecovery.lean](../Rati/Physics/LocalRecovery.lean) proves the lower bound even for adaptive tests. Start with a record shared by at least $2^{n-b}$ worlds when $b \le n$. To recover one expensive wire, follow a more common answer at every fresh probe. Each probe fixes one wire while retaining at least half the worlds. The answer fixes another wire without discarding any further worlds. Thus each recovery fixes at most $d+1$ coordinates and uses up at least one bit of the initial allowance of $b$ bits. Once that allowance runs out, every assignment of the remaining coordinates is possible, so no remaining exposed coordinate can be inferred from the others.

For a **visible layout that can depend on the world**, count the entire record, including the switch. The same inequality must hold for at least one realized layout. The fixed-layout construction does not imply that every menu can use its visible states arbitrarily. The switch example works because its two physical positions can realize exactly the extra parity bit the decoder needs.

## When the switch leaves an imperfect trace

The [physical traces experiment](PHYSICAL_TRACES.md) replaces perfect visibility with reports that can arrive late, expire, disappear or give the wrong value. In the four-wire switch example, exact recovery of the switch position keeps the optimum at five. If both positions can produce even one common record, the optimum returns to eight. The walkthrough covers the general result, pooling observations and the cost of purchasing samples.
