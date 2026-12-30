# When can a market withstand every trading schedule?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Lean entry point](../Rati/LogicalTheory.lean) · [Four examples](../examples/Universal.lean)

One claim starts in $[0,1]$. On day $n$ its possible payoffs are $[0,2^{-n}]$. Each midpoint gives the best possible one-day guarantee. Zero stays possible forever. **No price path is safe.** The reason appears when we compare a purchase today with a sale much later.

For comparison, the [announcement game](LOGICAL_ANNOUNCEMENTS.md) lets the market respond to a specified list. The [two-sided criterion](LOGICAL_TWO_SIDED.md) gives conditions under which a universal market exists whenever such responses do.

## Which trader gets to challenge the market?

Take a language $\Phi$, shrinking sets of worlds $W_n$, and payoffs $v_w:\Phi\to R$ over an Archimedean ordered field, including $\mathbb Q$ and $\mathbb R$. No syntax, Boolean operations, probability measure or common survivor is assumed. A portfolio $q$ has finite support. Write $v_w(q)$ and $p_n(q)$ for the corresponding linear combinations of payoffs and prices.

On day $i$ the order $T_i$ costs $p_i(T_i)$. The [stream criterion](../Rati/LogicalInduction/Market.lean) tests profit

$$
L_n(w)=\sum_{i=0}^n (v_w(T_i)-p_i(T_i)),\qquad w\in W_n.
$$

An exploit has one lower bound on all these values and no upper bound. A different world can witness the upside at each horizon. **Safety here quantifies over every schedule after the whole price path has been fixed.** A witness can use hindsight. The theorem imposes no complexity or continuity constraint.

[Computable schedules](LOGICAL_TRADERS.md) already suffice for this test on a computable rational path with decidable finite Boolean consistency. The [adaptive policy results](LOGICAL_INDUCTION_FRONTIERS.md#b1-choice-from-the-past) fix a class before constructing prices. The [online problem](LOGICAL_BRANCHING.md) asks for one pricing rule before the stream is known. These choices give different theorems.

## Three tests for a given path

[`Universal.unrestricted_iff`](../Rati/LogicalInduction/Universal.lean) proves that safety is equivalent to all three conditions.

| Test | Required bound | What a failure permits |
| --- | --- | --- |
| Local upside | At **each** date, any portfolio with a floor on $W_i$ also has a ceiling there. | A single purchase with bounded loss and unbounded upside. |
| Depth | From some date on, one $K\ge 1$ works for all days. Whenever $v_w(q)-p_i(q)\ge-1$ throughout $W_i$, this profit is at most $K$ there. | Increasingly asymmetric bets at successively smaller risk. |
| Movement | From some date $m$ on, one $V$ bounds the sum below for **every** sequence of positions. | Rebalancing into fresh profitable directions each night. |

For a live final day $n\ge m$, take an arbitrary holding $H_i$ each night whose payoff range on $W_i$ is at most one. Require

$$
\sum_{i=m}^{n-1}\left|p_{i+1}(H_i)-p_i(H_i)\right|\le V.
$$

Measuring changes in units of the current range allows a tiny absolute revision to be decisive. The directions can change with the evidence. If every claim is individually bounded on day zero, local upside follows. The full theorem also permits unbounded claims that can lose arbitrarily much in either direction.

**Why a uniform bound follows from safety.** If arbitrarily late runs can risk one and earn arbitrarily much, choose disjoint finite runs. Scale run $k$ to risk $2^{-(k+1)}$ and choose its upside large enough to survive the scaling. Earlier positions keep their loss bounds as worlds shrink. The combined schedule risks at most one. This [argument](../Rati/LogicalInduction/UniversalDepth.lean) already works with daily order sets containing zero and closed under shrinking an order toward zero. It underlies the [exposure results](LOGICAL_EXPOSURE.md).

**Why movement matters.** Writing the cumulative holdings as $H_i=\sum_{j\le i}T_j$ gives the [accounting identity](../Rati/LogicalInduction/UniversalVariation.lean)

$$
L_n(w)=v_w(H_n)-p_n(H_n)+\sum_{i<n}(p_{i+1}(H_i)-p_i(H_i)).
$$

Depth keeps prices between payoff bounds. A trader testing variation can pick the sign of each unit-range position to make the overnight term nonnegative while risking at most one on the final position. For sufficiency, a unit-risk account with available capital $a$ can hold a position of range at most $(K+1)a$. On a sufficiently late tail the movement budget is small enough to bound the resulting capital by induction. [`eventual_wealth`](../Rati/LogicalInduction/Universal.lean) bounds profit by $K+\delta$ for any $\delta>0$ after a suitably late start.

## A test without prices

A dated ticket specifies a portfolio $q$, a floor $b\le v_w(q)$ on its date, and a possible winner $u$ on that date. For a factor $D\ge1$ the ticket demands

$$
b+\frac{v_u(q)-b}{D}.
$$

[`centered_floor_iff`](../Rati/LogicalInduction/UniversalPacking.lean) shows that paying every demand on a day is precisely the one-day guarantee $K=D-1$. For existence, take **arbitrary finite lists, allowing repeated dates**, each with its own winner. If the shares sum to zero, the total demand must be nonpositive. Equivalently, the sum of the possible gains above the floors cannot exceed $D$ times the cash left from the floors. This is `Balanced`.

**[Existence theorem](../Rati/LogicalInduction/UniversalExistence.lean).** For countably many claims, a safe market exists exactly when local upside holds on every date and one factor $D$ works on some tail. The list test has no price or trader variable. Its floors may still require reasoning about infinitely many possible payoffs. The theorem gives no general decision procedure.

Return to $[0,2^{-n}]$. A purchase at $m$ has floor zero and winner $2^{-m}$, demanding $2^{-m}/D$. A sale at $n\ge m$ has floor $-2^{-n}$ and winner zero, demanding at least $-2^{-n}$. Choose $2^{-n}<2^{-m}/D$. The shares cancel with positive demand for every proposed $m,D$. This [two-ticket witness](../examples/Universal.lean) works even with a surviving world.

### Why the finite lists suffice

1. On a safe path the remaining variation is arbitrarily small sufficiently late. The last quote on any finite window then pays all earlier demands there with arbitrarily small additional depth. [Sum the inequalities](../Rati/LogicalInduction/UniversalPacking.lean) and use cancellation.
2. Conversely, take all ticket demands as lower bounds on prices. Cancellation rules out a positive bound on zero shares. Close under sums and nonnegative scaling, then [extend the comparisons](../Rati/LogicalInduction/UniversalCut.lean) until every portfolio has a decided cut.
3. A cut can lie in a gap of the field. The next step approximates each portfolio to within $\varepsilon_i$ times **its whole payoff range** on day $i$. Exact identities have zero range, so independent rounding of individual prices would be unsound. To add a claim, [an exact hedge fixes its price, or the best residual range is positive](../Rati/LogicalInduction/UniversalAffine.lean) relative to the finitely many claims already assigned. In the latter case [slightly more tolerance](../Rati/LogicalInduction/UniversalExtension.lean) makes room to choose a field element.
4. [Enumerate the claims](../Rati/LogicalInduction/UniversalApproximation.lean), sharing the tolerance across the extensions. Take $\varepsilon_i$ decreasing geometrically across days. Consecutive prices approximate the same cut, controlling total movement. The proof uses classical choice. Even when all inputs and outputs are rational, it need not yield an effective rule.

### How much capital?

`WealthAt m K` uses no trades before $m$ and bounds **net profit** by $K$ whenever loss through the tested horizon stays at most one. Gross wealth includes the initial unit. There are three useful levels of precision.

* [`wealth_iff_growth`](../Rati/LogicalInduction/UniversalReinvestment.lean) gives an exact multiplicative test. Invest the whole account each night in a unit-risk position, skipping negative overnight returns. Include the final payout in each plausible world. Every such product must be at most $1+K$. Normalizing any trading strategy by its accumulated positive gains proves sufficiency.
* [`uniform_wealth`](../Rati/LogicalInduction/UniversalCapital.lean) gives a direct estimate. Depth $K\ge0$ and variation $V$ from the same date give gross wealth at most $(1+K)2^N$ for any positive integer $N\ge2(K+1)V$.
* [`wealth_threshold_iff`](../Rati/LogicalInduction/UniversalExistence.lean) gives the sharp comparison allowing the start date to vary. For countably many claims with local upside, some attainable nonnegative net cap is strictly below $B$ exactly when some passing $D$ has $D-1<B$. The construction from $D$ costs arbitrarily little extra and preserves the tested start. For arbitrary languages use [realizable comparisons](LOGICAL_RESOLUTION.md#the-general-theorem-when-some-distinctions-never-resolve) in place of cancellation alone.

The reverse direction can require waiting. [`Release`](../examples/Universal.lean) opens on $[0,1]$ at half, then reveals one and stays there. Every unit-risk trader's net profit is at most one from the beginning. Yet selling on the first date and buying on the second defeats every finite cancellation factor from day zero. Conversely, [`Early`](../examples/Universal.lean) reveals zero after one day on $[0,\infty)$. No subsequent certainty can repair the first day's unlimited upside.

## Which assumptions can change?

| Change | Consequence |
| --- | --- |
| Complete ordered field | [One constant quote](../Rati/LogicalInduction/UniversalFixed.lean) suffices whenever any safe market exists, with no countability assumption. This is an offline replacement theorem. |
| Missing supremum | Even a [single claim on nested intervals](../Rati/LogicalInduction/UniversalCompleteness.lean) can have safe moving midpoints but no safe constant quote. The intervals have empty intersection in the field. Constant replacement for these markets characterizes order completeness. |
| Uncountably many claims | Over $\mathbb Q$, [one static market](LOGICAL_CARDINALITY.md) passes every ticket test and every countable restriction works. No safe market exists on the whole language. |
| No scalar worlds supplied | [Lower bounds on portfolios](LOGICAL_WORLDLESS.md) suffice for the path test. For existence, account for the value of residual shares. |
| Conjunction or product replication | [The logic can force finiteness](LOGICAL_PROFILES.md) of the remaining joint profiles. Approximate replication has a quantitative threshold. |
| Only selected orders and bounded exposure | [Exposure and carry](LOGICAL_EXPOSURE.md) replace the unrestricted test. |
| One rule chosen before the stream | [The branching market](LOGICAL_BRANCHING.md) separates countability, an effective generator and a uniform mistake bound. |

Run `lake build examples.Universal examples.Worldless` from the repository root. The names above are under `Rati.LogicalInduction.Universal` unless otherwise linked.
