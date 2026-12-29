# Can a learner publish what it just observed?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Reconstruction](LOGICAL_RECONSTRUCTION.md) · [Effective grouping](LOGICAL_EFFECTIVE.md)

**An exact price can expire before the learner publishes it.** In this problem a market already exists. We see one scalar observation each day and must issue our own quotes causally. A successful reconstruction stays safe against every trading schedule and approaches the source uniformly in units of current portfolio spread. If a claim has become completely silent, an arbitrarily small nonzero price for it is a large error by this measure.

## An example with dates

In the [checked example](../examples/LogicalScan.lean), a world pays any rational amount between $-1$ and $1$ on at most one claim. The other claims pay zero. On day $i$ run program $j$ on input $j$ for $i$ steps. Retire claim $j$ if a result strictly less than $i$ has appeared.

Program 16 pairs two successors. On input 16 its result is 323. Try a source which quotes $1/4$ on claim 16 through day 323 and zero everywhere else. It is safe since it becomes identically zero.

| Day | Observation or decision | Source | Published |
|---|---|---:|---:|
| 305 | Snapshot 17 reads claim 16 | $1/4$ | $0$ |
| 323 | Last day on which the claim can pay anything | $1/4$ | $0$ |
| 324 | Snapshot 17 is first published | $0$ | $1/4$ |
| 360 | Last day of that snapshot | $0$ | $1/4$ |
| 361 | The next snapshot is published | $0$ | $0$ |

No finite depth bound works on day 324. A finite number of such errors is harmless for the asymptotic criterion. To disprove safety one must produce a *single safe source* with errors at arbitrarily late dates. That is the point of the necessity argument below.

## The exact test for a scan

The evidence is a decreasing sequence of **signed boxes**. Whenever a world is possible, any vector supported inside its support with entries in $[-1,1]$ is also possible. A finite set of coordinates is **persistent** if some world activates all of them at each date. These witnesses may differ from day to day. Assume rational values and a program enumerating excluded pairs of dates and finite supports.

The [scan](../Rati/LogicalInduction/UniversalGroupSchedule.lean) reads coordinate $j<k$ on day $k^2+j$ in round $k$. It releases coordinate $j$ starting with snapshot $b(j)>j$, using a nondecreasing computable schedule. Snapshot $k$ is published from $(k+1)^2$ through $s_{k+1}$ inclusive, where $s_k=(k+1)^2-1$. Readings may be wrong by $2^{-i}$ on date $i$. The scan clips a reading to zero if it is consistent with zero.

[`Program.scan_iff_window`](../Rati/LogicalInduction/UniversalGroupScan.lean) says that some such scan succeeds exactly under the following three conditions.

1. **Life.** A world remains possible on every date.
2. **Grouping.** There is a computable assignment of labels $g(j)>j$ and a single finite bound on how many distinct labels any persistent set uses.
3. **Time to publish.** There are a computable wait $w(m)$ and a single rational $C\ge1$ such that for $k\ge w(m)$ every portfolio on coordinates below $m$ with spread at most one at $s_{k+1}$ already has spread at most $C$ at $s_k$.

The third condition includes portfolios with zero later spread. By scaling, those portfolios must already be constant at the earlier date. The time bound may depend on the prefix, while the factor $C$ must work on all prefixes.

**Why these conditions suffice.** On a finite prefix, search only for exclusions of support patterns using too many groups. Each of these exclusions must arrive. [Delay release](../Rati/LogicalInduction/UniversalGroupScanRelease.lean) until they arrive and the spread comparison applies. The first test controls movement from newly visible coordinates, the second controls stale readings.

**Why the delay matters.** If [spread can collapse too fast](../Rati/LogicalInduction/UniversalGroupScanNecessity.lean), select later rounds with increasingly large shrinkage. During each round, quote a small multiple of a possible payoff vector. Geometrically decreasing amplitudes keep the source safe, while the stale readings can violate arbitrarily large depth bounds at publication. This works with truthful answers.

**A useful simplification.** For a fixed schedule with $b(j)>j$ on live signed boxes, [three tests are equivalent](../Rati/LogicalInduction/UniversalGroupScanExact.lean). One can require the full noisy guarantee, just output safety on truthful answers, or even just finite variation of the output on truthful answers. All tests quantify over every safe source. This equivalence does not need computability of the supports.

When persistent supports have uniformly bounded size, [`Program.scan_iff_deadlines`](../Rati/LogicalInduction/UniversalGroupScanExampleWindow.lean) reduces the criterion to life and a computable date $f(j)$ by which every impermanent singleton must have disappeared. For the [program stream above](../Rati/LogicalInduction/UniversalGroupScanExample.lean), daily membership is primitive recursive but no such deadlines exist. Constant sources can be learned and a decoder without a computability requirement exists.

## Does choosing the next question help?

A separate [fixed stream](../Rati/LogicalInduction/UniversalGroupAdaptive.lean) defeats **every pair of programs** which chooses one finite rational linear question per date and publishes from the exact reply history. Each world still activates at most one claim. Daily exclusions are computably enumerable. Some programs learn all eventually constant safe sources, and a mathematical decoder works on all safe sources. Yet for each program pair there is a computable safe source on which the pair fails even relative agreement.

Here is how the stream makes the question matter. Assign a pair of fresh coordinates to a program pair, a possible past transcript and a small positive quote $d$. Simulate a continuation quoting $d$ on both. If no certificate of two nonzero predictions appeared, both coordinates would stay available, forcing such predictions from any learner which handles these eventually constant continuations.

On the certified date let $x,z$ be the question's weights on the pair, ordered so $|x|\le |z|$. [Retire the first coordinate](../Rati/LogicalInduction/UniversalGroupAdaptiveResponse.lean) and change the second quote to $d(1+x/z)$ when $z\ne0$. The scalar answer is still $d(x+z)$. If both weights vanish, no correction is needed. The learner repeats its nonzero forecast for a claim that now pays zero in every world.

Repeat with shrinking quotes. If the pair handles even the primitive recursive safe eventually constant inputs, this gives a [computable moving path](../Rati/LogicalInduction/UniversalGroupAdaptivePath.lean) approaching zero. The learner's computations halt and its output is unsafe. Even a [strictly increasing sequence of error dates](../Rati/LogicalInduction/UniversalGroupAdaptiveWitness.lean) is computable. Otherwise one of those simpler inputs is already a counterexample. The evidence stream is fixed before the learner is chosen. The defeating source can depend on the learner.

This second result permits partial programs outside the required runs. It leaves open what can be achieved with richer daily observations or stronger information about the evidence.

Run `lake build examples.LogicalScan` to check the dates and both separations.
