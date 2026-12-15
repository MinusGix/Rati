# When can a later circuit recover a physical trace?

A switch sends its position through three components. Their reports arrive one tick apart and each lasts one tick. A later circuit keeps a log. Up to one component can give the wrong answer.

**Does the log determine the switch position?** Each snapshot leaves both positions possible. The answer for the whole history depends on how failures persist.

| Allowed histories | Can the circuit recover the bit? | Reason |
|---|---|---|
| One component can be faulty for the whole experiment | Yes | At least two of the three components report the true bit. |
| The faulty component can change at every tick | No | At each tick the sole active component can be faulty. The same log is possible from either switch position. |

Both models give exactly the same possibilities at every individual tick. To tell what the log establishes, the circuit needs a model of **which observations can occur together**.

Run the [checked examples](../examples/Traces.lean) from the repository root.

```sh
lake build Rati.Counterfactual.TraceMemory
lake env lean examples/Traces.lean
```

## What passes between circuits?

In [Trace.lean](../Rati/Physics/Trace.lean), an action has a nonempty set of possible observations. A writer chooses the action and writes an internal message. A later circuit receives that message and one observation. Its response can be an entire program for answering future questions.

The guarantee is exact. Every observation allowed by the action has to work for every context that could produce it. No probabilities are assigned. The observation possibilities depend only on the action, so the model cannot leak extra information about the original world through the choice of faults.

For a binary action there are two cases.

* **The two sets of observations are disjoint.** The later circuit can identify the action. Any task achievable with a perfectly visible switch remains achievable.
* **The sets overlap.** Pick one common observation. A decoder that works on every allowed observation must work on that one regardless of the action. Hardwire that observation into the decoder and it can meet the same guarantee without seeing the trace.

These are `recoverable_iff`, `common_iff`, `supports_visible` and `supports_hidden`. The switch still has its physical effect in both cases. Only the information available to the reader changes. Occasional ambiguity may have a smaller effect on expected payoff. With more than two actions, overlap between one pair need not give a common observation for all actions.

A relay has access only to its incoming observation. If that observation was ambiguous, copying it to any number of downstream ports cannot resolve the ambiguity. For two successive binary links, some rewrite rule preserves the bit exactly iff each link can separately preserve it (`relay_iff`). This leaves room for an intermediate circuit to combine several observations **before** rewriting the bit.

## Follow the routes back to their sources

[Propagation.lean](../Rati/Physics/Propagation.lean) assigns each observation route a set of physical components it depends on. A reader sees a route during its arrival window, from arrival through the tick before expiry. Inactive routes yield an absent report. Within one joint observation, the environment may select

* up to $e$ erased components, silencing every route through them
* up to $f$ faulty components, allowing any Boolean report on each active, unerased route through them.

An unaffected route carries the true bit. Erasure is visible as absence. The decoder knows the routes and timing but does not see the fault sets. A faulty component can affect many reports and need not affect each the same way.

**Exact recovery is possible iff every set of at most $e+2f$ components misses some live route** (`fanout_iff`).

To see why, suppose two opposite bits give the same record. Set aside the erased components from the first explanation and the faulty components from both. A route avoiding all three sets would report the first bit faithfully. Its visible report rules out erasure in the second explanation, so it would also report the opposite bit faithfully. That is impossible.

Conversely, suppose $e+2f$ components suffice to touch every live route. Split the covering set into at most $e$ erasures and two groups of at most $f$ faults. Use the same erasures in both explanations. On the remaining routes, report true exactly on those touched by the first fault group. A false switch can explain the true reports with the first group. A true switch can explain the false reports with the second group.

### When three votes lose to two

| Port | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| Component | A | A | A | B | C |
| Received bit | 1 | 1 | 1 | 0 | 0 |

With one faulty component and no erasures, the only possible original bit is **zero**. Component A can explain all three ones. Explaining both zeros from a true switch would require faults at B and C. The executable decoder checks consistency with the whole record and returns zero.

### When to look

Give each of the three signals a lifetime of three ticks. With one possible fault, the interval in which a single snapshot determines the bit can be brief.

| Tick | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Live routes | A | A, B | A, B, C | B, C | C | None |
| Separate components, one fault | No | No | **Yes** | No | No | No |
| Separate components, one erasure | No | **Yes** | **Yes** | **Yes** | No | No |
| One common upstream component, one fault | No | No | No | No | No | No |

Two circuits can also pool views. At tick two, a circuit seeing A and B and another seeing B and C can recover the bit together. Neither can guarantee recovery alone. Their shared view of B counts as one source.

For samples across time or readers, the difference in the opening experiment has a precise form. With fixed fault sets, **for every** candidate cover there must be **some** sample with an untouched route (`persistent_iff`). With a fresh allowance at each sample, **some** sample must withstand **every** candidate cover (`changing_iff`). The latter assumes every combination of individually allowed reports is possible. It has no probabilistic independence assumption.

## What is the trace worth?

Return to the [sensor protection experiment](DECISION_MEMORY.md#a-visible-switch-is-memory). The installer sees which wires survived and may encode that information in one internal bit and one switch position. Each position protects one sensor at installation cost $c$. Afterward a wire is selected for a price increase and any wire can be queried. The decoder sees the selected index, the query, its memory bit and the trace. Here the full trace is supplied for free.

For $2k$ wires with $k$ at least two, [TraceMemory.lean](../Rati/Counterfactual/TraceMemory.lean) proves the exact worst total cost for reading weight $w$ (`through_iff`).

| Trace | Minimum total | Four wires, $c=2$, $w=3$ |
|---|---:|---:|
| Recoverable | $c+w(k-1)$ | 5 |
| Ambiguous | $c+w(2k-2)$ | 8 |

A recoverable switch can store the parity of one half of the wires. Internal memory stores the other half's parity. When a target is expensive the decoder consults its partners in that half. The [visible record bound](DECISION_MEMORY.md#how-far-can-extra-bits-go) proves that two bits cannot guarantee fewer readings. For an ambiguous switch, the hidden installation theorem applies even if the installer chooses its position based on the world.

### Buying observations

Suppose instead that each available sample costs $p$ and reads one component. Select the samples **before** seeing the world, so the selection itself cannot carry information. Failures affect a fixed set of components across the selected samples. At a uniform fee the optimal cost is the cheaper of

* ignoring the trace and paying $c+w(2k-2)$
* collecting one report from each of $e+2f+1$ distinct components and paying $p(e+2f+1)+c+w(k-1)$, if that many components are available.

For four wires, installation cost two, weight four and one possible fault, skipping the trace costs ten. Buying three separate reports at one unit each brings the total to nine. At two units each the best choice is to skip them. These are checked instances of `buy_iff`.

This model charges for the selected reports and subsequent wire readings. It assumes the reader can retain the whole selected record, pool reports and compute without further cost.

## What if the reader cannot keep the log?

[Streaming memory](STREAM_MEMORY.md) gives the reader just one report at a time. For the opening three pulses, three states suffice and two are impossible. The general results cover separate sources, visible erasures, the memory required at each tick and what changes when a clock can coordinate the updates.
