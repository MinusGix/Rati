# Can one market answer every trader?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Unrestricted trading](LOGICAL_UNIVERSAL.md) · [Evidence tests](LOGICAL_RESOLUTION.md) · [One-sided prices](LOGICAL_PRICE_MENUS.md) · [The price game](LOGICAL_PRICE_GAME.md)

Suppose every trader in turn can be given some price history on which it cannot exploit the market. Can we commit to **one history** before seeing any of the traders? The cost of computing that history is a separate question.

Take any decreasing sequence of live-world sets $W_i$, rational payoffs on an arbitrary language, and permitted rows $D_i\subseteq(\Phi\to\mathbb Q)$. A row can constrain infinitely many prices jointly. The constraints are fixed in advance. A portfolio $q$ has finite support. Write $v_w(q)$ for its payoff, $p(q)$ for its price and

$$
\operatorname{spread}_i(q)\le d
\quad\Longleftrightarrow\quad
v_w(q)-v_z(q)\le d\quad(w,z\in W_i).
$$

This convention works without extrema or completeness. A unit-spread order has spread at most one. The order can have arbitrary size in a direction known to pay a constant.

For the comparison between **separate adaptive** and **joint adaptive** answers, the [announcement game](LOGICAL_ANNOUNCEMENTS.md) works without contraction or any grid hypothesis. The stronger comparison with one market for all schedules depends on how evidence arrives.

## When one market suffices

Assume **contraction**. After a finite prefix, every unit-spread portfolio on day $i$ has spread at most $1/2$ on day $i+L$, for one common $L$. Assume also that eventually each claim has finitely many permitted prices per day and the joint row is **closed under finite agreement**. If each finite set of coordinates of a proposed vector agrees with some allowed row, the vector itself must be allowed. Independent finite menus satisfy this automatically. Menu sizes can grow without bound, and a single row set can have infinitely many members.

[`grid_criterion`](../Rati/LogicalInduction/CompactPanelUniversal.lean) proves the equivalence of the following statements.

1. **Separate answers.** For every expression strategy guaranteed to lose at most one on every price history, some permitted history prevents exploitation.
2. **A joint answer.** For every countable list of adaptive policies, some permitted history protects the entire list.
3. **A selector.** For any such lists described by finite reads of an external input, the answer can also be chosen by finite reads, separately for each row.
4. **A universal market.** One permitted history protects every trading schedule, including schedules chosen with hindsight.

The claim language can be uncountable. Neither a surviving world nor bounded claims nor an existing safe market is assumed. Expression strategies are causal, continuous in the prices they read and allowed to use the current quote. There is no requirement that the sequence of expressions be computable. An adaptive policy may additionally branch on past information. Finite reads of a description give a continuity statement, without an algorithm for finding the reads.

Failure yields **one** expression strategy with one unit of downside on all rational histories, even those outside the menus. For every gain target there is a finite deadline, common to all permitted histories. By then some live world on each history has witnessed a gain above the target. The witness and its date may depend on that history. The stronger assertion that every live world eventually witnesses the gain holds for a particular failure below.

## A test using evidence alone

[`evidence_iff`](../Rati/LogicalInduction/CompactPanelEvidence.lean) gives the following test with no reference prices. Every row must be nonempty.

* **One date.** On each $W_i$, every portfolio with a lower bound also has an upper bound. Two-sided unbounded payoffs are allowed.
* **Two dates.** On a tail, one $D\ge 1$ must work for all $j\ge i$ and all portfolios. If $b$ is a floor at $i$ and $B$ is a ceiling at $j$, require $v_w(q)-b\le D(B-b)$ throughout $W_i$. This is [persistence](LOGICAL_RESOLUTION.md).
* **All dates together.** On a tail, choose $a_i\ge0$ with bounded partial sums. For each date $i$ and each finite panel of unit-spread portfolios, a single $p\in D_i$ must pass every member. Whenever any $j\ge i$ certifies a floor $b$ on that portfolio, require $p(q)\ge b-a_i$. The panel may include both signs of any position.

If some $W_i$ is empty, only nonempty rows and the one-date test remain. Otherwise all three tests are necessary and sufficient under the assumptions above. The floor test uses the same allowance for the entire panel. It costs nothing extra to ask about a second claim or an affine combination of the first two.

For example, suppose two claims always pay the same. All multiples of their difference have zero spread. A panel can demand both signs at arbitrarily large scale. A closed finite grid must eventually admit exact equality, simultaneously with the other constraints. Testing each quote on its own would miss this requirement.

## Why the three tests work

### How far ahead must a sample look?

Fix a date $i$ and a precision $\epsilon>0$. Suppose some later date makes **all** unit-spread portfolios from $i$ have spread at most $\epsilon$. Call this uniform resolution at each starting date. The delay can depend on $i$ and $\epsilon$. Contraction implies it. Pointwise resolution allows the delay to depend on the portfolio too.

[`samples_iff` and `safe_samples_iff`](../Rati/LogicalInduction/UniversalSampling.lean) characterize this intermediate condition. One can choose horizons $f(i)$ such that **any** choices $w_i\in W_{f(i)}$ give prices $Q_i=v_{w_i}$ with bounded total variation in units of the available spread exactly under uniform resolution. On a live stream those samples can all be made universally safe exactly when the one-date and two-date tests also hold. This works over any Archimedean ordered field. It removes the need to count the claims or take limits in the field.

Choose nondecreasing horizons at precision $2^{-(i+1)}$. Consecutive samples differ by at most this amount on every current unit-spread position. Conversely, if a single starting date never reaches a requested uniform precision, take successive pairs of samples on opposite sides of a surviving disagreement. This defeats any proposed horizons. The portfolio witnessing disagreement can change from pair to pair.

These are existence results using future evidence. A rule for choosing among known streams before seeing their futures is a separate [online learning](LOGICAL_BRANCHING.md) problem.

### Who pays for an order every day?

[`inventory_iff`](../Rati/LogicalInduction/UniversalDaily.lean) shows that contraction is equivalent to a common bound on the spread of cumulative holdings built by adding one unit-spread order per day. Divide the orders into blocks. Older blocks contract geometrically. For the converse, repeat a single order until the aggregate bound forces its spread to halve.

On live evidence this is also equivalent to [existence of a funding benchmark](../Rati/LogicalInduction/UniversalForward.lean). For some $m$ and $B>0$, every sequence of unit-spread orders beginning at $m$ earns at least $-B$ in every live world at every date. The sampled prices above suffice. At any funding benchmark, taking the adverse sign of each overnight move at half scale proves finite variation. The local ceiling and eventual depth conditions from the [unrestricted criterion](LOGICAL_UNIVERSAL.md) are still needed for safety against all schedules.

### From a panel to an attack

A [finite test against a benchmark](../Rati/LogicalInduction/CompactPanel.lean) asks for $Q_i(q)-p(q)\le a_i$ on the entire panel. At the sampled prices, passing this test or the later-floor test implies passing the other with an extra $2^{-(i+1)}$. Thus the two [budgets](../Rati/LogicalInduction/CompactPanelFuture.lean) coincide.

If there is no budget, choose failed tolerances with divergent total, using zero on skipped dates. On a failed panel a [continuous response](../Rati/LogicalInduction/CompactPanelResponse.lean) blends orders as their advantage rises from half the tolerance to the full tolerance. Its spread stays at most one. On every row its advantage is nonnegative. On a permitted row it earns at least half the selected tolerance over the benchmark. After scaling by the funding reserve this trader [eventually beats every target in every live world](../Rati/LogicalInduction/CompactPanelAttack.lean), uniformly over permitted paths. This conclusion needs contraction and liveness alone.

If the one-date test fails, a [single scaled order](../Rati/LogicalInduction/CompactPanelLots.lean) already has unbounded upside. If persistence fails and one-date tests pass, no funding benchmark can have depth. [Normalize the skewed bets](../Rati/LogicalInduction/CompactPanelSkew.lean) to unit spread. Each risks at most $\epsilon$ at the benchmark and can earn more than $1/2$. A [gap in the possible portfolio prices](../Rati/LogicalInduction/CompactPanelGaps.lean) lets a continuous expression act as a binary switch on permitted rows. Buy the first cheap bet, or keep selling at a premium above $\epsilon$. The fractions spent on purchases [telescope](../Rati/LogicalInduction/CompactPanelCash.lean) even on off-menu paths, where the switch may be fractional. Enough sales or one purchase [beats a chosen target](../Rati/LogicalInduction/CompactPanelTarget.lean). [Pooling delayed accounts](../Rati/LogicalInduction/CompactPanelDepth.lean) handles all targets with one strategy.

### From a panel to a market

On a [closed grid](../Rati/LogicalInduction/CompactPanelGrid.lean), finite agreement gives one row passing all portfolios simultaneously. Testing every multiple forces exact agreement with the reference on zero-spread positions. The resulting price path has bounded total relative distance from a safe benchmark and is itself universally safe.

On more general row sets, a permitted vector may only be available for *each finite panel separately*. With eventually bounded claims, [a filter of trials](../Rati/LogicalInduction/CompactPanelFilter.lean) keeps all finite tests available. Freeze the orders submitted at one candidate row and price those portfolios on a second nearby trial. This controls the [actual price error](../Rati/LogicalInduction/CompactPanelOrders.lean) on the orders the policies make. A [wealth estimate](../Rati/LogicalInduction/UniversalSlippage.lean) transfers safety when each error is at most a summable allowance times one plus the order's spread. The [selector](../Rati/LogicalInduction/CompactPanelSelect.lean) adds one policy per day. When the evidence passes the one-date and two-date tests, this gives the exact [finite-panel criterion](../Rati/LogicalInduction/CompactPanelEvidence.lean) even for arbitrary nonclosed menus. To **deduce** persistence from individual protection, it suffices that every open interval of each portfolio's allowed prices eventually contains a missing subinterval, with a common starting date for all portfolios.


## What if prices and payoffs can both grow?

A finite panel of **fixed** portfolios can miss a trade that reacts to the current row. In [`LogicalAmplification`](../examples/LogicalAmplification.lean), the world $w$ ranges over all rationals. Two claims pay $w$ and $0$. The permitted quotes are $(x,y)=(t,1/t)$ for $t\ge1$. Only positions in the second claim have finite spread, so the stream contracts, and zero prices on both claims are universally safe before imposing the menu.

For every finite panel and any positive tolerance choose a large enough $t$. All fixed tests pass. But sell $x^2y$ units of the second claim. This earns $(xy)^2$ on every world, nonnegative for **all** quotes and exactly one for each permitted row. Here the tiny error $y$ allows a trade whose size grows with the other price.

[`Scaled.FutureTest`](../Rati/LogicalInduction/CompactPanelUnbounded.lean) repairs this. In the same trial, allow a second finite list. Each entry gives a constant-payoff portfolio $q$ on $W_i$ and a finite list of claims $J$, with repetitions allowed. Require the **same** permitted row to satisfy

$$
\left|p(q)-v_w(q)\right|\prod_{j\in J}\max(1,|p_j|)\le 1.
$$

The right side can be made arbitrarily stringent by taking multiples of $q$. In the example, testing two units of the second claim with the first claim in $J$ gives $2\le1$ on every permitted row.

This list is both necessary and sufficient under contraction on live evidence with local finite upside and persistence. It works for arbitrary joint sets of allowed rows, without any boundedness, closedness or countability assumptions. For the version that also infers persistence, retain [the gap condition](../Rati/LogicalInduction/CompactPanelReduction.lean).

* **Why these multipliers?** A [growth bound](../Rati/LogicalInduction/CompactPanelGrowth.lean) covers the feature grammar of constants, prices, addition, multiplication, maximum and safe reciprocal. Conversely, every displayed product is expressible. A [penalty trade](../Rati/LogicalInduction/CompactPanelPenalty.lean) earns the square of the amplified error against the benchmark without adding any spread.
* **Why only constant portfolios?** [Eliminate](../Rati/LogicalInduction/CompactPanelClearing.lean) one constant direction at a time. The second list controls its price. Once none remain on this finite support, [payoff differences bound the coefficients](../Rati/LogicalInduction/CompactPanelPivot.lean) of normalized positions. This allows the [comparison of two trials](../Rati/LogicalInduction/CompactPanelQuotient.lean) without bounding individual prices.
* **When is the second list redundant?** [For each coordinate separately](../Rati/LogicalInduction/CompactPanelOrders.lean), it suffices that either its live payoffs or its permitted quotes be bounded. The choice and bound may vary with the claim and the date. This includes closed grids. A common date after which all coordinates meet this condition suffices.

The exact distinction here depends on the expression language. Allowing arbitrarily fast growth functions as primitive features would require checking the corresponding multipliers.
