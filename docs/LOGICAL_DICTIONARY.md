# Which concepts determine a learner's forecasts?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Evidence tests](LOGICAL_RESOLUTION.md) · [Agreement](LOGICAL_STABILITY.md) · [History records](LOGICAL_RECORDS.md)

Imagine a learner reporting a price for each individual fact. A colleague wants a price for an infinite weighted sum of those facts. No finite combination of the reported facts can reproduce that sum on every world. Could two safe learners agree on all the reports and still disagree on the total?

**Sometimes the reports determine even the total.** In [one example](../Rati/LogicalInduction/UniversalDensityDyadic.lean) a world is a finite set $F$ of integers. Report $j$ pays $2^{-(j+1)}$ if $j\in F$ and zero otherwise. The extra claim pays their sum. The first $N$ reports approximate the total with error at most $2^{-N}$ uniformly over all worlds. The reports never settle, and different safe forecasts exist. But any two safe markets agreeing on the reports in the sense below must agree on the total.

This is a model of concept formation by **choosing reusable predictions**. A concept can express a difference or a combination of claims. It can carry information about many individual questions. [History records](LOGICAL_RECORDS.md) ask a different question about compressing the learner's input.

Compare [giving an existing payoff a new name](LOGICAL_NAMING.md) with [adding a question about a price](LOGICAL_CONCEPT_TESTS.md). The former changes the claims available for trade. The latter changes which orders can be chosen.

## What the observer sees

Assume live evidence and an Archimedean ordered price field except where the hypotheses are explicitly weakened. Fix a dictionary of portfolios $B_j$ over the original language. On date $i$ the observer can read $p_i(B_j)$ and combine finitely many readings with weights $u_j$. Write $Bu=\sum_j u_j B_j$. The reduced market has payoffs $w\mapsto v_w(B_j)$. [Trading the underlying shares](../Rati/LogicalInduction/UniversalDictionaryRead.lean) reproduces the reduced trader's profit on every date and in every world. Consequently every safe full market restricts to a safe reduced market.

As in [the agreement theorem](LOGICAL_STABILITY.md), two markets agree if their quote differences become arbitrarily small **relative to the current payoff spread**, uniformly over all currently bounded portfolios. In the reduced market apply this definition to all finite combinations $u$ of the books. It takes account of cancellations between reported claims. If all books are individually bounded, [checking just the individual readings](../Rati/LogicalInduction/UniversalCoordinates.lean) for ordinary convergence suffices for two safe markets.

The dictionary **determines** the forecasts if agreement of the readings implies agreement on the entire language, for every pair of safe markets. It is **dense** if for each $q$ of bounded spread at some date $m$, and each $\varepsilon>0$, there is an $n\ge m$ and a finite $u$ such that

$$
v_w(q-Bu)-v_z(q-Bu)\le\varepsilon
\qquad\text{for all } w,z\in W_n.
$$

Measuring the spread of the residual makes an arbitrary cash offset free. The approximation can improve through better combinations, the arrival of evidence, or both. There is no uniform approximation date, common bound on portfolio size, or finite time search requirement.

## The identification theorem

For live evidence with at least one safe full market, assuming a countable language or an order-complete price field,

$$
\text{the dictionary determines all safe forecasts}
\quad\Longleftrightarrow\quad
\text{the dictionary is dense}.
$$

Countability can be weakened further. It suffices for the **space of bounded payoffs modulo constants** to be spanned by a countable family on arbitrarily late dates. That family can change and can be independent of the reports being evaluated. See [`SpannedOften.determines_iff`](../Rati/LogicalInduction/UniversalDensityRank.lean).

**[Why approximation suffices](../Rati/LogicalInduction/UniversalDensity.lean).** This direction needs no restriction on the field beyond the Archimedean assumptions and none on the size of the language. Approximate one position to half the requested accuracy. The residual is cheap in a comparison of safe quotes because both eventually respect payoff bounds. Wait for agreement on the fixed combination of readings, which is itself now bounded. The remaining variation budgets turn these separate successes into a simultaneous bound.

**[How a missing concept is witnessed](../Rati/LogicalInduction/UniversalDensityDual.lean).** Take a position $q$ with bounded spread on some date. Suppose every residual for $q$ retains spread greater than $\varepsilon$ forever. Give every $Bu$ value zero in a proposed *change* of prices. Give a residual with spread at most $d$ the lower bound $-d$. These comparisons are consistent under addition and nonnegative scaling. The missing approximation permits also requiring a change of at least $\varepsilon$ on $q$.

Complete these comparisons and approximate them with decreasing errors on pairs of worlds, whose payoffs are $v_w-v_z$. This gives a sequence of price changes with bounded total variation. Their size is at most a constant times the current spread on the full language and tends to zero in relative units on the books. A [small shift of any safe reference market](../Rati/LogicalInduction/UniversalTilt.lean) in this direction keeps it safe. The original and shifted markets now answer the observer alike while disagreeing on the full problem.

This argument also explains why a dictionary containing only zero positions is informative precisely in the [resolution case](LOGICAL_STABILITY.md), under the same assumptions.

## Can we build a whole market from the reports?

Distinguish identifying a forecast from *extending a specified safe forecast* on the dictionary. In the following statements assume live evidence. For asymptotic extension check [local upside and persistence](LOGICAL_RESOLUTION.md#how-to-test-two-dates) on the **full** language. Neither follows just from pricing the smaller market.

| What the books can express | What can be recovered | Additional assumptions |
| --- | --- | --- |
| Every bounded payoff on every date from $m$ is exactly cash plus a book portfolio | [Same book quotes and same wealth cap from $m$](../Rati/LogicalInduction/UniversalDictionaryCapital.lean) | Local upside from $m$. No persistence condition for this fixed-start statement. Any ordered field. |
| All bounded payoffs are exactly representable on arbitrarily late common dates | [A safe extension agreeing asymptotically with the reports](../Rati/LogicalInduction/UniversalDictionaryLift.lean) | Any Archimedean ordered field and arbitrary language |
| Each bounded payoff is approximable to arbitrary accuracy at its own later dates | [A safe extension agreeing asymptotically with the reports](../Rati/LogicalInduction/UniversalDensityLift.lean) | Countable language, countable span on arbitrarily late dates, or complete field |
| An arbitrary dictionary | [An exact extension test](../Rati/LogicalInduction/UniversalDictionaryLift.lean) | One attainable system of comparisons on full portfolios must be followed by the reduced prices on the books |

The first row depends on preserving a representation for **one more night**. A position affordable with one unit of backing has a floor and hence a finite range. Write it as a book position plus cash on $W_i$. The same identity holds on $W_{i+1}\subseteq W_i$. Exact pricing of the identity preserves both its overnight change and its terminal gain. Thus both sides have the same [reinvestment test](../Rati/LogicalInduction/UniversalReinvestment.lean). A fixed cap from a specified start and an arbitrarily late start are different questions.

For the next two rows, the full comparisons come from hedges on the books. An earlier ticket's upside is retained up to the persistence factor $D$. If the reports have net depth $K$, exact later representation covers that ticket at gross factor $D(K+1)$. For approximate representation, any $L>D(K+1)$ suffices. For a ticket with gain $g>0$, spend at most

$$
\frac{g}{D(K+1)}-\frac{g}{L}
$$

on residual spread. If $g=0$ the floor alone suffices. The proof then has to round one common set of comparisons, the [realization step](LOGICAL_RESOLUTION.md#the-general-theorem-when-some-distinctions-never-resolve). It constructs an extension for a fixed history. It gives no online algorithm for finding the books or choosing the prices as the history unfolds.

## Why the order of the quantifiers matters

Over $\mathbb Q$ one can have a safe market on the reports and **an eventually exact report for each claim**, yet no safe prices for the full language. In a second version there are safe markets on both sides, but a particular safe forecast on the books still has no extension. The language is uncountable in these examples.

Here is the construction in [`Delayed`](../Rati/LogicalInduction/UniversalDelayModel.lean). Set $r_k=2^{-k}$. Pick rational $c_k$ approaching a missing cut so fast that $|c_i-c_k|\le r_k^2/2$ for $i\ge k$. [No rational $z$](../Rati/LogicalInduction/UniversalDelayRatio.lean) can obey $|z-c_k|\le t r_k$ for every $k$ at any fixed $t>0$.

A world contains a rational table with only finitely many nonzero columns. Each entry belongs to $[-1,1]$ and the second row $B$ is nonnegative. Denote the first row by $A$, and the other rows by $C_k$. Form sequences

$$
A_{j+1}-A_j,\qquad B_{j+1}-B_j,\qquad
A_j-c_k B_j-r_k C_{k,j}.
$$

For each sequence $s$ and each bitstream $x$, the full language includes the exact claim paying $\sum_j x_j r_{j+1}s_j$. This sum is finite in every single world. The books report all table entries and copies of all these sums. The first two families are always exact. A report for comparison $k$ can err by at most 12 before day $k$, and is exact thereafter. All payoffs have magnitude at most 15.

* **The reports admit prices.** On day $i$ set $A_j=c_i/2$, $B_j=1/2$ and, for $k\le i$, $C_{k,j}=(c_i-c_k)/(2r_k)$. Set the other entries and all reported sums to zero. Each active series then has zero signal. These price tables have infinitely many nonzero columns. [Truncation](../Rati/LogicalInduction/UniversalDelayClosure.lean) justifies using them against any finite portfolio. [The price proof](../Rati/LogicalInduction/UniversalDelayPrices.lean) gives net depth three and variation at most two.
* **The evidence passes the finite tests.** Reflect pending errors about their true values. Each possible world and its reflection average to a profile that remains possible forever. This gives persistence at two. Combining this with the prices on the reports gives [cancellation at eight](../Rati/LogicalInduction/UniversalDelay.lean) from day zero.
* **The full prices are impossible.** If a rational quote respects every floor, its entry prices must price every exact binary subseries with uniformly vanishing tail error. [A sequence with infinitely many nonzero coefficients](../Rati/LogicalInduction/UniversalSubseries.lean) would give distinct prices for uncountably many sparse binary selections. Each of the displayed signals must therefore be eventually zero in the **price table**. The first two price rows stabilize at constants $a,b$. If $b\ne0$, looking sufficiently far along each comparison row gives $|a/b-c_k|\le r_k/|b|$, an impossibility. Thus [the second row is eventually priced at zero](../Rati/LogicalInduction/UniversalDelayObstruction.lean), even though every entry can pay one above a zero floor. This rules out finite depth on a single date.
* **The obstruction survives the existence of full prices.** Allow each profile and its negative. The zero market is safe on the full language. Half of the previous report prices [is safe on the reduced one](../Rati/LogicalInduction/UniversalDelaySignedPrices.lean). It quotes $1/4$ on every second-row entry. For any safe full market there are indices $n,j$ such that on every date from $n$ onward, every column from $j$ onward shows [a discrepancy of at least $1/8$](../Rati/LogicalInduction/UniversalDelaySigned.lean). Even one fixed column can witness the failure.

## Exactly where completeness enters

The [field characterizations](../Rati/LogicalInduction/UniversalDensityField.lean) separate two assumptions. Either of the following universal statements would imply order completeness, even restricted to countably many worlds and a countable dictionary.

1. Whenever a live market admits safe forecasts, every determining dictionary is dense. The [signed example](LOGICAL_STABILITY.md#evidence-for-agreement) defeats this over an incomplete field. Even observing only zero suffices because all safe learners agree, although a payoff distinction persists.
2. Given local upside and persistence, a dense dictionary admitting safe prices always gives some safe full market. Add **all** binary subseries to the atom example at the top of this page. The dictionary stays dense. [Existence on the enlarged language](LOGICAL_CARDINALITY.md) forces every bounded cut to have a price in the field.

In ordinary countable propositional languages both problems disappear for this theorem. [Finite observation](LOGICAL_OBSERVATION.md) changes the test again. With an incomplete field, an infinite exact report can identify a market that no sequence of finite observations can identify. Even an identifying scan may fail to allow [safe publication](LOGICAL_RECONSTRUCTION.md). Density can require waiting for evidence and using bigger portfolios as the requested accuracy increases. Quantifying the computation, storage and observation cost of such approximations would connect this result to [resource-bounded critics](LOGICAL_PRECISION.md) and [which records to acquire](LOGICAL_RECORDS.md).
