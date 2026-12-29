# Learning to publish a market

Suppose you can ask for one quote per day. Which other quotes should wait for it before you publish? Even when the target is safe, the answers are exact and you eventually copy every price correctly, a trader may make unbounded profits on your revisions.

**In a signed box market the decisive quantity is the number of different release groups one world can touch.** An upper bound on this number lets the learner reveal arbitrarily large groups of claims. Without such a bound, even a learner allowed a new finite look at a constant target for each forecast must sometimes fail.

For the cost of publishing an observation after it has gone stale, see [the scan criterion](LOGICAL_SCANS.md).

## A first example

A world chooses a band of claims from the list $0$–$3$, $4$–$15$, $16$–$63$, and so on. It pays any amount between $-1$ and $1$ independently on each claim in that band and zero elsewhere. A constant rational market quotes $1/2$, $1/8$, $1/32$, … on the successive bands. This is a [safe market](LOGICAL_UNIVERSAL.md) against all trading schedules.

Start with a table of zeros. Scan coordinates repeatedly and publish each answer as soon as it arrives. Each quote changes at most once. But the changes on claims $4^k$ through $4^{k+1}-1$ add up to

$$3\cdot 4^k \cdot \frac{1}{2\cdot 4^k}=\frac32.$$

One can hold a different claim each night. The sum diverges and the table is unsafe. In contrast, if the whole band becomes visible together, a position with unit payoff spread can put only a limited total stake on that band. It can no longer collect the changes one by one.

[Run the example](../examples/LogicalProbe.lean) with `lake build examples.LogicalProbe`. The first four claims are read on days 16 through 19 and published on day 25. The next twelve appear on day 289. This timing works on **every** safe moving target and every reply sequence within the stated tolerances.

## The exact test

Take countably many claims over an Archimedean ordered field. Evidence shrinks the set of possible worlds over time. In [signed boxes](../Rati/LogicalInduction/UniversalGroupEvidence.lean), each world has entries in $[-1,1]$. Changing any entries on its support within this interval, including setting them to zero, always gives another possible world that day. Individual worlds may have infinite support.

A finite set $F$ is **persistent** if on every date some possible world is nonzero on all of $F$. The witness can depend on the date. Write $S$ for all such sets. Then $S$ contains the empty set exactly when some world survives on each date.

A [grouping](../Rati/LogicalInduction/UniversalGroups.lean) is a partition into finite sets. Give each claim $j$ its group label $b(j)$. The test is

$$S\ne\varnothing\quad\text{and}\quad\exists b,\ K<\infty\quad \forall F\in S,\quad |\{b(j):j\in F\}|\le K.$$

The partition is chosen once for the stream. [`Boxes.possible_iff`, `Boxes.scan_iff` and `Boxes.constants_iff`](../Rati/LogicalInduction/UniversalGroupCriterion.lean) show this test equivalent to each of the following tasks.

* A learner sees exact finite prefixes of a safe **constant** target. Each date's entire published row depends on a finite prefix, whose length can depend on the date and the target. The learner must publish a safe market [agreeing asymptotically](LOGICAL_STABILITY.md) with every such target.
* An adaptive observer asks one finite portfolio question per day. A causal decoder must safely track every safe **moving** target on every admissible transcript.
* The fixed coordinate scan with error radius $2^{-n}$ admits the specific decoder below.

[Identification alone](LOGICAL_OBSERVATION.md) only needs $S\ne\varnothing$. Allowing every finite support passes identification and fails reconstruction. Given a proposed partition, choose one claim from each of arbitrarily many groups.

For a static market specified by a list of permitted finite supports, apply the test directly to the list. Taking all subsets makes no difference. If every singleton is listed, [`table_decodes_iff`](../Rati/LogicalInduction/UniversalGroupTable.lean) shows that publishing the latest answer immediately works on all targets exactly when support sizes are uniformly bounded. On an individual safe constant target with truthful replies, bounded partial sums of absolute prices are necessary and sufficient for the table itself to be safe.

## How to publish

Delay each group together, keeping the overlap bound. Choose a release round $b(j)>j$ for each claim. In moving evidence wait long enough that on the visible finite prefix every still possible support pattern is persistent. Such a date exists for each finite prefix since each excluded pattern disappears once and for all. The [scheduling proof](../Rati/LogicalInduction/UniversalGroupEvidence.lean) accounts for all the claims enabled together.

1. On day $n$ ask for coordinate `(Nat.unpair n).1`. Store zero when the reply interval contains zero. This prevents noise on a known zero from producing a spurious trade.
2. In round $k$ use the readings at dates $k^2+j$ for all $j$ with $b(j)\le k$. The learner has all those readings before day $(k+1)^2$.
3. On that day publish the entire new row and keep it until the next publication. Keep zero on the other claims.

The [decoder](../Rati/LogicalInduction/UniversalGroupSchedule.lean) needs only the release rounds. Its safety proof has three parts.

* [Revealing new groups](../Rati/LogicalInduction/UniversalGroupTruncate.lean) takes a variation bound $V$ on a sufficiently late tail to at most $K/2+(1+K)V$ on the persistent market. Add up one unit-spread position per newly revealed group. Each world sees at most $K$ positions of absolute payoff at most $1/2$ each. Value them at the last quote and charge intervening changes to the original variation.
* [Reading at different dates](../Rati/LogicalInduction/UniversalGroupRead.lean) costs at most the movement of the target within each round plus twice the sum of the error radii. The rounds are disjoint. No factor proportional to the length of the row is needed on the movement term.
* [Restoring temporary worlds](../Rati/LogicalInduction/UniversalGroupMoving.lean) preserves the variation bound. Agreement on individual claims along arbitrarily late dates, combined with finite variation, yields safety and agreement on the original market.

## Why grouping is forced

Consider any learner passing the constant-target test. Encode a sequence of persistent finite supports $F_t$ by

$$p(j)=\sum_{t\le j,\ j\in F_t} 2^{-t-2}.$$

Each coordinate uses only finitely many terms. Each finite portfolio sees a mixture of allowed worlds of total weight at most $1/2$, padded with the zero world. [The resulting constant prices have depth bounded by three](../Rati/LogicalInduction/UniversalGroupUniformPrice.lean), even in the presence of the extra temporary worlds.

Safety gives a bound on the learner's late movement for each such sequence. [A Baire category argument](../Rati/LogicalInduction/UniversalGroupUniformCylinder.lean) fixes a finite initial segment on which one tail and one finite bound suffice for all extensions. The remaining freedom includes writing any one allowed support at a fixed positive weight $\delta$.

Now [choose successive cutoffs](../Rati/LogicalInduction/UniversalGroupPartition.lean). Wait until the forecasts on all allowed truncated supports below the current cutoff are accurate. Put the next cutoff beyond every input coordinate needed to determine these forecasts. If a support touches many of the resulting intervals, retain just its part in intervals of one parity. The empty intervals between them keep the next new part invisible to the earlier forecasts. Except for the initial intervals, each occupied interval forces movement of at least $\delta/2$ over disjoint stretches of time. The common movement bound therefore limits how many intervals the support can touch. This supplies the partition required by the test.

The proof may choose release dates using the entire evidence law. Two further questions are [how many laws can share a reader](LOGICAL_ADVICE.md) and [when such a reader can be programmed](LOGICAL_EFFECTIVE.md).

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Observation](LOGICAL_OBSERVATION.md) · [Learning across histories](LOGICAL_BRANCHING.md)
