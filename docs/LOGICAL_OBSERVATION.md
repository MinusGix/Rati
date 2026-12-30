# How much can one answer reveal?

A dictionary of reusable concepts can identify an entire safe market. Does an observer need the whole dictionary on the same date? Would choosing the next question in response to the last answer help? Can the observer publish its own forecasts safely while learning?

**For identification, one fixed recurring scan with positive errors is as powerful as adaptive exact finite batches.** There can still be a gap between that scan and an infinite exact report. Producing a safe forecast from the replies is a [further requirement](LOGICAL_RECONSTRUCTION.md).

## What agreement means

Here and on the reconstruction branch, a market is safe against all trading schedules along its price history. Work over an Archimedean ordered field, with shrinking nonempty sets of possible worlds $W_n$. A question is a finite portfolio $q$ of claims. The reply concerns its quoted value $P_n(q)$. A bounded question has finite payoff spread on some date, hence on all later dates.

Two safe markets **agree** if for every $\varepsilon>0$, from some date onward their difference on every portfolio with payoff spread bounded by $d\ge0$ is at most $\varepsilon d$. The date is common to all portfolios. Cash-equivalent claims have to agree exactly once this condition holds. This is [`Approaches`](LOGICAL_STABILITY.md). Identifying a market only asks that all safe markets consistent with the readings agree in this sense.

## Three kinds of simultaneous report

A simultaneous report tests all bounded finite combinations of books in the [dictionary](LOGICAL_DICTIONARY.md), with error measured relative to their payoff spread. Let $g_n\ge0$ be the permitted disagreement on the observed dates. [`Dictionary.samples`](../Rati/LogicalInduction/UniversalReadout.lean) requires the comparisons on all sufficiently late observed dates.

| Tolerances on the observed dates | Exact test for identification |
| --- | --- |
| Zero arbitrarily late | `Exact`. Eventual equality on all bounded combinations suffices to imply agreement on the full language. |
| Eventually positive and arbitrarily small arbitrarily late | `Determines`. Agreement on the reported market implies agreement on the full language. |
| Eventually bounded below by a positive number, including a finite observation schedule | `Consensus`. All safe full markets already agree. |

The dates can be very sparse. For a fixed portfolio, safe paths cannot repeatedly drift a fixed distance apart and return. This permits comparison at selected late dates. In the coarse case, a small nonzero displacement toward a different safe market would evade every late test. See [`samples_iff_exact`, `samples_iff_determines` and `samples_iff_consensus`](../Rati/LogicalInduction/UniversalReadout.lean).

## Finite questions

Fix a nonempty menu $A$ of bounded questions and a safe reference market $P$. This time a [probe](../Rati/LogicalInduction/UniversalProbe.lean) chooses one question $q_n\in A$ and an **absolute** error radius $r_n\ge0$ using the earlier replies. Any answer $y_n$ with $|y_n-P_n(q_n)|\le r_n$ is admissible. An identifying probe must work on every pair of safe markets and every transcript accepted by both.

The following conditions are equivalent.

1. One adaptive probe identifies every safe market.
2. Given the entire path of $P$ in advance, one can choose a finite list of exact questions per date that distinguishes $P$ from all safe markets that do not agree with it. List sizes need no uniform bound.
3. A countable list of questions from $A$ forms a determining dictionary.
4. One fixed scan of such a list identifies every safe market. At date $n$ it asks question `(Nat.unpair n).1` with positive error radius $2^{-n}$.

The [hindsight theorem](../Rati/LogicalInduction/UniversalBatch.lean) explains why condition 2 is so useful. Follow a truthful run of any adaptive observer. Matching the finite answers exactly reproduces the run, regardless of how later questions are chosen. Collect every question on that run. If the collection failed to determine, a different safe market could [match the finite answers exactly](../Rati/LogicalInduction/UniversalFiniteRead.lean). The proof corrects one price at a time without disturbing earlier equalities. Each correction either has a bounded direction available or the new equality is already forced by the preceding ones. Moving to sufficiently late samples makes the corrections cheap.

Conversely, the scan revisits each question with arbitrarily small error. Two markets accepting its replies differ on each revisited question by at most $2^{1-n}$. [The scalar criterion](../Rati/LogicalInduction/UniversalScalar.lean) and safety turn these comparisons into agreement on the dictionary. This proof gives no deadline for the last error. It need not produce a program for enumerating the required books.

With a countable language or an order-complete field, [`Probe.exists_iff_dense`](../Rati/LogicalInduction/UniversalBatch.lean) replaces condition 3 by a test on payoffs. Every eventually bounded portfolio must be approximable by combinations of that countable list, with arbitrarily small residual spread on some later date. This gives a precise objective for choosing which concepts to measure.

## When simultaneous exact readings are stronger

Over an order-complete field [an exact identifying countable dictionary of bounded books admits a noisy scan](../Rati/LogicalInduction/UniversalBatchGap.lean). Over the rationals even a countable language can fail this implication.

Take all worlds in $[-1,1]^{\mathbb N}$ over the field, with coordinate claims $e_j$. Let $r_k=2^{-k}$ and take field elements $c_k$ approaching a [missing cut](../Rati/LogicalInduction/UniversalMissingRatio.lean) so rapidly that $|c_i-c_k|\le r_k^2/2$ for $i\ge k$. Report the books

$$e_0-c_k e_1-r_k e_{k+2}.$$

A bounded price difference $z$ annihilating all these books cannot have $z_1\ne0$. The ratio $z_0/z_1$ would approximate the missing cut with errors bounded by a constant times $r_k$. Once $z_1=0$, the equations force all other entries to vanish too. Yet on any finite selection ending at $k$ one can set $z_1=1$, $z_0=c_k$ and fill in the auxiliary coordinates within the cube. This world and its negative show that the residual spread when approximating $e_1$ is at least two.

[`ExactGap.exact` and `not_dense`](../Rati/LogicalInduction/UniversalDensityExactGap.lean) prove the contrast. [`no_batches`](../Rati/LogicalInduction/UniversalBatchGap.lean) rules out even the hindsight finite tests on **any** safe reference. The simultaneous report carries information no finite stage of this observation process can supply.

## Reading and publishing

Give the observer access to every individual coordinate on the same cube. The ordinary scan now identifies. Still, for any adaptive probe and any causal rule for publishing a market there is a constant target with coordinates $\pm1/2$ whose truthful replies leave an error of at least $1/2$ on arbitrarily large coordinates **on every date**. Each published row depends on just finitely many target coordinates along a truthful run. [The diagonal construction](../Rati/LogicalInduction/UniversalDecodeCube.lean) chooses a single target defeating all the rows. Even requiring only pointwise convergence alongside safety cannot solve this problem.

The [reconstruction theorem](LOGICAL_RECONSTRUCTION.md) isolates exactly which restrictions on joint activity remove this obstruction.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Choosing concepts](LOGICAL_DICTIONARY.md) · [Common readers](LOGICAL_ADVICE.md)
