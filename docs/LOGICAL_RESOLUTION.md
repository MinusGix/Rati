# What must the evidence preserve?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Trading criterion](LOGICAL_UNIVERSAL.md) · [Concept formation](LOGICAL_DICTIONARY.md) · [When markets agree](LOGICAL_STABILITY.md)

Suppose a new proof settles one claim each day. Every particular question will be answered. Does any safe way to quote prices exist while we wait?

**The answer depends on which bets disappear.** A payoff that can be either $0$ or $1$ and becomes identically $1$ destroys the entire upside of a short position above its old floor. If this keeps happening to fresh claims, every price path is exploitable by some schedule. A payoff taking $-1,0,1$ that becomes identically zero can lose its two extremes symmetrically. In [two explicit streams](../examples/LogicalAgreement.lean) the first has no safe prices and the second has safe constant prices. Both have a unique surviving world.

Here worlds shrink with time. Throughout this guide assume a **live** stream, with at least one world on each date. Prices and payoffs lie in an Archimedean ordered field, which may be $\mathbb Q$. Safety is the [unrestricted criterion](LOGICAL_UNIVERSAL.md#which-trader-gets-to-challenge-the-market) on a given stream. The proofs of existence can use all its future evidence.

## How to test two dates

Take a finite portfolio $q$, a floor $b$ valid throughout $W_i$, and a ceiling $B$ valid throughout $W_n$ for $n\ge i$. Write $v_w(q)$ for its payoff. Require

$$
v_w(q)-b \le D(B-b)\qquad(w\in W_i).
$$

[Persistence](../Rati/LogicalInduction/UniversalFixedTests.lean) requires a single $D\ge1$ from some start $m$ onward, for **all** $i\ge m$, $n\ge i$, $q,b,B,w$. Use every certified ceiling to avoid assuming a maximum exists. A surviving fraction of the upside may move to a different world.

[Two opposite trades](../Rati/LogicalInduction/UniversalTwoDates.lean) force this inequality. Buy $q$ at $i$ with floor $b$ and sell it at $n$ with floor $-B$. If the two [ticket demands](LOGICAL_UNIVERSAL.md#a-test-without-prices) must sum to at most zero, the earlier demand is at most $B$. Conversely, persistence at $D$ pays all such two-ticket tests at $D+1$. The extra unit permits upside on the later sale too.

A fixed $q$ **resolves** if, once it is bounded, its payoff range eventually falls below every positive threshold. We require this for each fixed portfolio separately. It [suffices for every individual claim's range to become arbitrarily small](../Rati/LogicalInduction/UniversalSettling.lean) since a portfolio uses finitely many claims. Checking only claims that already have a bound can miss a distinction. For example, if $z$ ranges over the rationals and $b$ over $0,1$, both $z$ and $z+b$ are unbounded. Their difference is a bounded bet on $b$.

## A decision tree for existence

First check **local upside at every date**. A portfolio with a lower bound must have an upper bound. Failure on one date is fatal. The condition is automatic for individually bounded claims. For the table, assume live evidence and local upside.

| Setting | Necessary and sufficient for some safe path |
| --- | --- |
| Countably many claims or a complete field | [Persistence and a uniform bound for single-date cancellation tests at arbitrarily late dates](../Rati/LogicalInduction/UniversalSlices.lean) |
| At most $d$ spanning portfolios up to cash on arbitrarily late dates | [Persistence alone](../Rati/LogicalInduction/UniversalRank.lean) |
| Each bounded position resolves, with countably many claims or a complete field | [Persistence alone](../Rati/LogicalInduction/UniversalTwoDates.lean) |
| Each bounded position resolves, any language and field | [Persistence and arbitrarily accurate quotes for future floors](../Rati/LogicalInduction/UniversalFutureFit.lean) |
| No extra hypotheses | [One coherent, sufficiently deep set of price comparisons admitting separate approximations on each date](../Rati/LogicalInduction/UniversalRealization.lean) |

In the first row, countability can be weakened to a countable [dictionary of portfolios](LOGICAL_DICTIONARY.md) spanning the bounded payoffs up to cash on arbitrarily late dates. Both the dictionary and the dates may vary. These criteria quantify over all portfolios. A finite certificate of failure at a given factor need not give an algorithm for deciding the existence of a uniform factor on a tail.

### Why single dates and pairs suffice

A ticket specifies a date, shares $q$, a valid floor $b$ and a possible winner $w$ on that date. At gross factor $F$ it demands $b+(v_w(q)-b)/F$. A list passes if its demands sum to at most zero whenever its shares sum to zero.

Suppose persistence holds from $m$ at $D$ and the single-date tests pass at $A$ on arbitrarily late dates. Take any finite list from the tail and choose one passing date after all its dates. For each ticket, keep its shares and its floor. Persistence supplies a new winner on that date with gain arbitrarily close to or above $1/D$ of the old gain. Each old demand at $DA$ is therefore covered to arbitrary accuracy by the corresponding new demand at $A$. Shares still cancel. The new list passes, so the original one does too. This [retiming argument](../Rati/LogicalInduction/UniversalSlices.lean) uses no approximation of prices, cardinality hypothesis or order completeness.

The product is sharp **at a fixed start date**. On day zero take $k$ claims with possible profiles $0$, $e_j$ and $D e_j$, where $e_j$ is the $j$th unit vector and $D\ge2$. From day one only the $e_j$ remain. The best persistence factor is $D$. The best single-date factor from day one onward is $k$. Buy one of each coordinate at zero floor on day zero and sell the basket on day one, when it pays exactly one. The total demand is $Dk/F-1$. The uniform mean of the surviving vertices pays every ticket at $F=Dk$. See [the proof](../Rati/LogicalInduction/UniversalFace.lean) and [the rational calculation](../examples/LogicalFace.lean) with $D=2$, $k=3$ and surplus $1/5$ at $F=5$. Moving the start to day one removes this particular cost.

### How long a list is needed?

If all shares in a finite list belong to a $d$-dimensional subspace, [positive rescaling of at most $d+1$ tickets](../Rati/LogicalInduction/UniversalSupport.lean) preserves both the total shares and the total demand. Retain the dates and winning worlds. The extra coordinate in the linear dependence argument records demand.

This is sharp. On the static simplex $0,e_1,\dots,e_d$, the factor needed to pass every list of length at most $k$ is [exactly $\min(k,d+1)$](../Rati/LogicalInduction/UniversalSimplex.lean) for positive $k$. Pairs on a single date cannot replace the longer tests. More generally, on a single date with $d$ spanning portfolios, factor $d+1$ always suffices. To see why, average over the winning worlds of a shortened list. Each ticket receives at least its floor plus one share of its own upside. [Cash offsets](../Rati/LogicalInduction/UniversalFiniteRank.lean) make the same calculation work for a dictionary with redundant entries.

## When resolution removes the single-date tests

If each bounded position resolves, a finite list admits a common later date when all its ranges are tiny. On that date **any one surviving world** nearly pays every demand at $D$, by persistence. Its evaluation is linear, so prices for cancelling shares sum to zero. Taking arbitrarily small errors proves the [exact equivalence](../Rati/LogicalInduction/UniversalTwoDates.lean) at the same starting date and the same $D$.

There are two different capital statements.

* Over a complete field the factor $D$ gives a constant price vector bounding gross wealth by $D$ from that very date. This statement tests constant prices.
* With countably many claims the [strict thresholds](../Rati/LogicalInduction/UniversalTwoDates.lean) coincide. For a given $A$, a path and a start date exist with net upside capped strictly below $A$ per unit risk exactly when some tail passes a persistence test with $D-1<A$. This permits changing the start date and does not claim attainment at equality.

With binary claims, every remaining disagreement supplies a bet with exactly two outcomes. Once such a distinction exists on a tail with persistence, it cannot disappear entirely. [Resolution plus persistence](../Rati/LogicalInduction/UniversalBinary.lean) therefore forces a single remaining payoff profile after a common cutoff. All safe paths eventually quote it exactly. The same reasoning works if [two-valued portfolios separate the profiles](../Rati/LogicalInduction/UniversalBinaryTests.lean). Compare [product closure](LOGICAL_PROFILES.md), which forces eventual finiteness even without resolution.

## What if the price field has gaps?

On date $i$ pick one vector $p$ over the price field. For every portfolio of spread at most $d\ge0$ on $W_i$ and every floor $b$ proved on **any later date**, including $i$, require

$$
b\le p(q)+\varepsilon d.
$$

[`FutureFit`](../Rati/LogicalInduction/UniversalFutureFloors.lean) tests one vector, one date and one precision. `FutureQuotes` asks for a vector for every such date and every $\varepsilon>0$. The choices can be unrelated. It even suffices to find one arbitrarily late date at each requested precision, since a later approximation works for all earlier, wider ranges.

On resolving evidence this is exactly the extra hypothesis needed alongside local upside and persistence. At zero tolerance one vector working for all dates gives the corresponding constant-price criterion. In both cases the reason is that every defensible lower comparison on a bounded position is [approached from below by future floors](../Rati/LogicalInduction/UniversalFutureFit.lean).

**A uniform rounding gap.** A [world](../Rati/LogicalInduction/UniversalPrefixMarket.lean) is a finitely supported sequence $y$ in $[-1,1]$. On date $n$ require $y_j=1/2$ for $j<n$. Every bitstream $x$ is a claim paying $\sum_j x_j y_j 2^{-(j+1)}$. Each individual range is at most $2^{1-n}$. No world survives forever.

* [Each date](../Rati/LogicalInduction/UniversalPrefixCenters.lean) has a quote of net depth one. A separate constant vector works on each finite window at depth three. Persistence and the full cancellation test hold on every tail with best gross factor four.
* Every countable sublanguage admits [a safe path](../Rati/LogicalInduction/UniversalPrefix.lean). Over an incomplete field the full language has none. The least tolerance for `FutureFit` is [exactly $1/4$ on every date](../Rati/LogicalInduction/UniversalPrefixFit.lean).
* The quote using just the compulsory entries achieves the quarter. Any smaller tolerance forces strictly positive singleton prices in proportion to their dyadic weights. Pricing all binary subseries with controlled remainder would then realize [every missing supremum](LOGICAL_CARDINALITY.md). Waiting longer leaves an entire tail of this problem.

## The general theorem when some distinctions never resolve

Many long-run prices can coexist. To specify a candidate, record comparisons $(q,b)$ meaning that the price of $q$ is at least $b$. Require correct cash bounds, addition, nonnegative scaling, and a decision of at least one of $(q,b)$ and $(-q,-b)$ for each threshold. No chosen number for the limiting price is required.

A single set $C$ of such comparisons must cover every ticket demand from some date at a common factor. Require also that, on each live date of that tail and for any positive $\varepsilon$, a single ordinary price vector satisfies

$$
(q,b)\in C,\quad \operatorname{spread}_i(q)\le d
\quad\Longrightarrow\quad b\le p(q)+\varepsilon d.
$$

The spread notation always means a bound on pairwise payoff differences. A zero spread permits no error. [`exists_iff_realizable`](../Rati/LogicalInduction/UniversalRealization.lean) proves that this condition and local upside exactly characterize safety **for arbitrary claim languages over any Archimedean ordered field**. [`wealth_iff_realizable`](../Rati/LogicalInduction/UniversalRealization.lean) also gives the sharp strict capital thresholds.

* From safety, take every price inequality that eventually holds and [extend the comparisons coherently](../Rati/LogicalInduction/UniversalCut.lean). The remaining variation bounds the error of a current quote against any such extension. All sufficiently late quotes honor all earlier demands on a tail after an arbitrarily small relaxation of the depth.
* Given the comparisons, approximate them [with geometrically decreasing errors](../Rati/LogicalInduction/UniversalExistence.lean). A decision at every threshold bounds the difference between consecutive quotes by the sum of their tolerances in units of today's spread. This yields finite variation. The reserve in the ticket demands absorbs the rounding error.

The choice of which comparisons to keep is observable. Two realizable systems give [the same asymptotic forecasts](../Rati/LogicalInduction/UniversalCutAgreement.lean) precisely when neither forces a lower bound strictly above the other's upper bound on a position bounded at some date. Changing a decision at a tied threshold has no effect. This leads to the [test for which concepts must be retained](LOGICAL_DICTIONARY.md).
