# Which price menus let a logical inductor exist?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Changes of language](LOGICAL_NAMING.md) · [Choosing a market](LOGICAL_MARKET_SEARCH.md) · [Computable search](LOGICAL_COMPUTABLE_SEARCH.md)

**A market maker's freedom depends on which mistakes are possible together.** A proof calendar and a separate range of possible values for each formula can leave the answer completely undetermined. Here is a pair of streams on which we can compute the difference exactly.

## The same proofs and opposite answers

Number claims from zero. Group the dates into blocks

$$
[0],\quad [1,2],\quad [3,4,5,6],\quad [7,\ldots,14],\ldots
$$

All claims in a block are proved true on the first date of the next block. On date $i$, the price of claim $i$ must be one or have a discount of at least $1/(i+1)$. All other quotes are free. In particular the path that quotes the final answer everywhere is allowed.

A world is a set of failed claims in a single block whose proof has yet to arrive. All other claims pay one. Compare two models.

| Possible failures | How much can a buyer stake while risking one? | Value of the required discounts |
|---|---|---|
| Any subset of one block | One unit **per block**, allocated among its claims | The sum of the maxima, $1+1/2+1/4+\cdots=2$ |
| At most one claim | One unit **per claim** | The harmonic series, unbounded |

In the first model every prescribed countable family of adaptive policies admits a common safe market, even with **all** prices in $[0,1]$. In the second, **one** causal sequence of continuous orders with a one-unit loss limit beats **every** permitted market, even allowing arbitrary rational prices off the diagonal. For each gain target it supplies a deadline independent of the chosen market.

The models agree on the possible payoffs of **each** claim at **every** date. They disagree on the possible losses of a portfolio. The risk bound applies to a whole position in one world, so excluding simultaneous failures makes it cheaper to take many positions.

[Worked Lean example](../examples/LogicalPriceMenus.lean) · [Market separation](../Rati/LogicalInduction/CompactRiskBlocks.lean) · [Sharp cost of two](../Rati/LogicalInduction/EffectiveLoadBlocks.lean)

## The general price test

Let $W_n$ be decreasing sets of possible worlds, initially nonempty and for now live at every date. Claim $j$ pays a rational $v_j(w)\le 1$. Assume

* each claim has some finite lower bound on $W_0$, possibly different for every claim
* for each $j$ and each $\epsilon>0$, after some date every remaining world has $1-v_j\le\epsilon$. A claim may remain open forever.

There need be no common decision date, survivor, computable evidence stream, finite projection table, or countability assumption on the set of claims. Below we [change the direction and units](#true-false-and-graded-decisions) independently for each claim. The menus $D_{nj}$ are arbitrary sets of rationals. They can be unbounded and need not contain any of their limit points.

A cell $i=(n,j)$ is **settled** if every $w\in W_n$ gives $v_j(w)=1$. Otherwise it is **open**. Write $L_j(w)=1-v_j(w)$. Test the following three conditions.

1. **Every menu is nonempty.** This includes the first few dates.
2. **Settled prices can eventually be arbitrarily accurate.** From one common date onward, at every settled cell and for every rational $\epsilon>0$, some $p\in D_{nj}$ has $|1-p|\le\epsilon$. Either side of one is allowed. The order of these quantifiers matters. An enforced error of $2^{-n}$ on one settled cell each day can be exploited by scaling the orders.
3. **A bound on finite portfolios.** Choose one rational $0<c\le 1$, a starting date $m$ and a finite bound $B$. The following test must work for *every* finite set of cells $S$ dated at least $m$.

For each $i=(n,j)\in S$ choose an interval $(d_i,r_i)$ of missing discounts. It must satisfy

$$
0<d_i<r_i<cL_j(w_i)\quad\text{for some }w_i\in W_n,\qquad
(1-D_{nj})\cap(d_i,r_i)=\varnothing .
$$

Choose nonnegative rational shares $x_i$. Whenever

$$
\forall t,\ \forall w\in W_t,\qquad
\sum_{\substack{i=(n,j)\in S\\n\le t}}x_iL_j(w)\le 1 ,
$$

we must have

$$
\boxed{\displaystyle \sum_{i\in S} x_i d_i\le B .}
$$

Each interval can use its own witness $w_i$. Each inequality on the portfolio uses **one world for all earlier purchases**. Gaps are charged by the endpoint $d_i$ nearest one, however narrow the missing interval itself. The test uses no traders, price histories or computations over infinite portfolios.

The initial cutoff matters when even a single row can contain infinitely many unrelated risks. A given trader places only finitely many orders on a given date. It cannot extract unbounded profit from infinitely many different bounded claims all available just once.

[Definitions](../Rati/LogicalInduction/CompactRisk.lean) · [`Risk.criterion`](../Rati/LogicalInduction/CompactRiskCriterion.lean) · [`Risk.complete_of_fades`](../Rati/LogicalInduction/CompactRiskComplete.lean)

## What the test decides

A market is a rational price path. An order from date $s$ for $q$ shares contributes $q(v_j(w)-P_s(j))$ to the mark in a world still possible on date $t\ge s$. Exploitation means that all cumulative marks have some common lower bound and have no common upper bound. Different high marks can use different worlds. Safety for a family means that no member exploits.

The three conditions together are equivalent to each of the following.

| Quantifiers | Allowed price dependence |
|---|---|
| For each single funded expression sequence there is a safe market | A fixed sequence of finite order lists. Quantities can depend on prices through that date. The loss limit is one on every rational price path. |
| For every countable list of adaptive policies there is one safe market for the whole list | Each policy can use the **entire** strictly earlier price history to select today's finite order list. There is no assumed funding limit. |
| For each suitably described family there is a selector of safe markets | If the chosen book at every fixed history depends locally on finitely many external inputs, the **whole price row** at each date can have that property. |

Today's quantities use the repository's [expression language](../Rati/LogicalInduction/Features.lean) of rational constants, price reads, addition, multiplication, maximum and safe inverse. The list and expression sizes can grow arbitrarily. The first row of the table says one strategy at a time. The second says the market maker sees the countable family first. A single market against all possible policies simultaneously would be a different theorem.

The selector reads finitely many coordinates of an external input $u:C\to V$ at the particular $u$ and date in question. It need not be computable or respect a separate calendar of when input coordinates are released. The restriction to continuous expressions for current prices is essential. Compare [unrestricted trading](LOGICAL_UNIVERSAL.md), [exact price readers](LOGICAL_TRADER_CLASSES.md) and [computable selection](LOGICAL_COMPUTABLE_SEARCH.md).

If the conditions fail, a **single funded expression sequence** works for all paths satisfying the menus. For every $B$ there is an $N$ such that every such path reaches a mark above $B$ strictly before $N$. This direction is vacuous if no path can fit the menus. All loss bounds still hold on every path.

## Why the obstruction works

Fix a target $B>0$. Put $H=2B+2$ and $c=1/H$. Failure of the portfolio bound provides a finite position after any requested start with value at least $H$. Choose the loss witness $L_i=L_j(w_i)>0$ for each gap.

Order the cells by date, breaking ties arbitrarily. Let $\alpha_i$ be a continuous ramp from zero at discount $d_i$ to one at $r_i$. The order at cell $i$ is half of

$$
x_i\alpha_i-\frac{H}{L_i}(1-\alpha_i)\prod_{h<i}\alpha_h .
$$

* On arbitrary prices the purchases can lose at most one before halving. The sale fractions sum to at most one by telescoping. Wherever a sale is active the discount is below $L_i/H$, so sales together can also lose at most one. The factor $1/2$ funds the whole strategy.
* On an allowed path each ramp has value zero or one. The first sale beats the target in its witness world after accounting for other losses. If all the orders buy, the collected discounts already suffice at the final trading date. Waiting for all the proofs is unnecessary.

A geometric allocation to increasingly ambitious tests, with later and later start dates, gives finitely many active orders on every date and a single one-unit account. A persistent gap at settled claims has a shorter proof. Buy a scaled quantity proportional to $1-p$ and earn a multiple of $(1-p)^2$ with no downside.

[Sale fractions](../Rati/LogicalInduction/CompactRiskAttackChoice.lean) · [Loss accounting](../Rati/LogicalInduction/CompactRiskAttackBudget.lean) · [Finite orders](../Rati/LogicalInduction/CompactRiskAttack.lean) · [Pooling](../Rati/LogicalInduction/CompactRiskPoolMix.lean) · [Settled cells](../Rati/LogicalInduction/CompactRiskPool.lean)

## Why the positive direction works

**1. Put each day's uncertainty in its own units.** At each open cell choose a rational upper bound $u_{nj}$ for the remaining loss, at most twice a loss still possible there. A worst world need not exist. Introduce a copy indexed by $(n,j)$ with payoff $\max(0,1-L_j/u_{nj})$. From date $n$ onward the clipping is inactive. Only on date $n$ does this copy carry the menu constraint. Returning to original units preserves profit. Each constrained position in copies projects to a position with identical aggregate loss and gap value, using width $c/2$.

[Scales](../Rati/LogicalInduction/CompactRiskScale.lean) · [Projected positions](../Rati/LogicalInduction/CompactRiskScaledPosition.lean) · [Restoring prices](../Rati/LogicalInduction/CompactRiskRestore.lean)

**2. Reuse risk.** The portfolio bound on one tail implies arbitrarily small bounds on later tails. Otherwise we can repeatedly find a new basket of value at least some fixed positive amount. Wait for half of the account used by the entire previous position to become available. Buy half the next basket. The values add without the possible loss ever exceeding one. This argument already works in the original units, before rescaling.

**3. Cover the gaps by dated worlds.** Finite separation converts the portfolio bound to a dual certificate. A row is a world still live at time $t$ and covers purchases through $t$ in proportion to their loss there. If the portfolio bound is $B$, any total weight strictly above $4B$ suffices on any finite list of cells to cover twice every missing left endpoint. One factor of two allows a rational representative even without a largest gap. The other supplies slack for blending. The constant four is a construction bound.

Group the late dates into blocks with geometrically small budgets. A mixture can be reused inside its block and is paid for when introduced. This yields a common summable fee schedule for all finite tests. The mixtures themselves can depend on the finite test. Conversely a schedule with total fees bounded by $B$ bounds the corresponding gap objective by $B/2$.

[Reuse](../Rati/LogicalInduction/CompactRiskPoolPositions.lean) · [Finite duality](../Rati/LogicalInduction/CompactRiskCoverFinite.lean) · [Schedules](../Rati/LogicalInduction/CompactRiskCover.lean) · [Converse](../Rati/LogicalInduction/CompactRiskCoverIff.lean)

**4. Keep prices rational.** A finite partition of mass and value at each requested precision, together with an ultrafilter on finite tests, selects compatible representatives. Any finite set of requests can be approximated by a *single* schedule to the requested accuracies. Blend a hidden price $X$ near one with the active mixture. At mass $m$ and weighted payoff $v$ the new price is $(X+v)/(1+m)$. The window of available discounts makes the allowed preimages dense. Use the [adaptive market construction](../Rati/LogicalInduction/CompactUniformBlend.lean) on these preimages.

**5. Pay for approximation.** The policies' orders determine how much precision is needed before each row. Give the first $n+1$ traders summable daily profit error. Only the finitely many prices actually entering a finite profit comparison have to agree with a common schedule. A decreasing stake rule pays for changes of mixture while preserving unbounded gains. Prices of settled cells are inserted at suitable precision into *all* dependent expressions. The omitted settled trades and the finite initial segment have bounded total effect. Reflection handles menus approaching one from above.

[Compatible tables](../Rati/LogicalInduction/CompactRiskTable.lean) · [Choosing prices](../Rati/LogicalInduction/CompactRiskQuotes.lean) · [Precision](../Rati/LogicalInduction/CompactRiskPrecision.lean) · [Capital](../Rati/LogicalInduction/CompactRiskTransfer.lean) · [Settled orders](../Rati/LogicalInduction/CompactRiskSolve.lean) · [Unbounded menus](../Rati/LogicalInduction/CompactRiskFold.lean)


## True, false and graded decisions

The [endpoint theorem](../Rati/LogicalInduction/CompactLanguageEndpoint.lean) allows a rational final value $t_j$ and any nonzero multiplier $a_j$ such that $a_j(t_j-v_j(w))\ge 0$ on initial worlds. Apply the test to transformed values and prices $p\mapsto 1-a_j(t_j-p)$. The multiplier can have either sign. Neither the units nor the approach direction need agree across claims.

For a Boolean claim that settles false, replace the price by $1-p$. After this change a live world contributes exactly one unit of loss for each share of a claim on which it disagrees with the final answer. A still-open claim can always lose a full unit. This gives the simpler absolute-width test in [`Decision.criterion`](../Rati/LogicalInduction/CompactDecision.lean). See [naming a derived claim](LOGICAL_NAMING.md) for the formula-level result.

There are two useful boundary cases in [`Risk.complete_of_fades`](../Rati/LogicalInduction/CompactRiskComplete.lean).

* If $v_j$ has no lower bound on $W_0$ but is bounded above by one, sell $1/\max(1,1-p)$ shares on date zero. This yields an [immediate obstruction](../Rati/LogicalInduction/CompactRiskUnbounded.lean) with loss at most one on every path.
* If some $W_n$ is empty, only finitely many dates matter. With the per-claim bound and nonempty menus any path through them suffices. The precision and gap tests are unnecessary in this case.

## How much risk must be recovered?

Two different assumptions suffice in place of convergence. The proof of [`complete_of_renewal`](../Rati/LogicalInduction/CompactRiskComplete.lean) uses them at separate steps.

1. **The reference price is possible to arbitrary finite accuracy.** On each date and for each finite list of claims, some live world brings them all within any requested positive tolerance of one. With one as an upper bound, this is [exactly equivalent](../Rati/LogicalInduction/CompactRiskFace.lean) to the all-ones price respecting every portfolio floor.
2. **Eligible positions eventually release some fixed fraction.** Choose a positive width, a start date and some $\rho>0$. For *each* finite position admitted by the test at that width and start date, the worst joint loss must eventually be at most $1-\rho$. The required wait can depend on the position. It need not be computable. The width and start date can be combined with those in the price test by taking the smaller width and the later date.

Only the second condition is needed to turn [bounded cost into vanishing tail cost](../Rati/LogicalInduction/CompactRiskRenewal.lean). If this stronger cost test already holds, the reference condition suffices along with nonempty menus and precision on settled claims. [The attack](../Rati/LogicalInduction/CompactRiskComplete.lean) needs neither of these two assumptions.

Requiring recovery for **all** portfolios would bring back the convergence assumption. Given a bound $u>0$ on one claim's remaining loss, buy $1/u$ shares. Recovery gives a new loss bound $(1-\rho)u$. [Iterate](../Rati/LogicalInduction/CompactRiskRecovery.lean) on the same claim. Even arbitrarily late opportunities to repeat this purchase suffice. Thus it matters that we can exempt claims whose prices offer no eligible gaps.

## Four ways to simplify the test

### Finite menus that vary by cell

Take a live stream with one-sided convergence and the per-claim bounds above. For **every** date and claim prescribe a finite set of quotes. The [exact test](../Rati/LogicalInduction/CompactRiskFinite.lean) is that every menu is nonempty and that after one common date **all claims are settled and all menus contain one**. The menu sizes may grow arbitrarily fast. Their union can be infinite.

To see why, choose an upper bound $u$ for the remaining loss within a factor of two of a loss still possible. A purchase of $1/u$ shares risks at most one. A gap starting at $d$ would yield $d/u$ in the portfolio test. Vanishing tail cost therefore forces [density](../Rati/LogicalInduction/CompactRiskDensity.lean) of the available discounts throughout $(\epsilon u,cu)$ at every sufficiently late open cell, for a common $c>0$ and any fixed $0<\epsilon<c$. No finite menu is dense there. This argument also works for infinite menus that are dense on no interval. At settled cells those menus need only approach one.

### A finite collection of menus

Suppose open cells can still pay zero and payoffs lie in the unit interval. A menu recurring arbitrarily late at settled cells must have one in its closure. A menu recurring arbitrarily late at open cells must be dense in an interval just below one. With finitely many distinct menus these checks and nonemptiness suffice. A common width and a common starting date then work across all of them. See [`Risk.repeated_iff`](../Rati/LogicalInduction/CompactRiskRecurring.lean).

The two block models at the top use infinitely many different menus. Their small, changing gaps are the reason the full portfolio comparison is needed.

### One designated cell per date

Let $q_n$ be the designated open claim. Assume it takes values in $[0,1]$ and can pay zero on its designated date. Allow precisely $M_n$ there and leave other quotes unrestricted. The signal that returns one common answer on $M_n$ and a different answer for each forbidden price has the [moving window criterion](LOGICAL_SIGNAL_COST.md). It is equivalent to joint priceability when each $M_n$ is nonempty. Every other claim is still available for trading.

For a threshold $0\le t_n\le 1$ allow either $p=1$ or $1-p\ge t_n$. The criterion reduces to one uniform upper bound on $\sum_{i<N}x_it_i$ over all dates $N$ and all feasible stakes $x$. No convergence hypothesis on $t$ is required. See [`Track.criterion`](../Rati/LogicalInduction/CompactRiskTrackCost.lean) and [`Track.joint_threshold_iff`](../Rati/LogicalInduction/CompactRiskThreshold.lean).

### The independent stream of fresh claims

Let $W_n$ contain all bit assignments making claims $j<n$ true. For $j\ge n$, buying claim $j$ on date $n$ exposes the portfolio throughout $[n,j]$. The entire portfolio test becomes a question about intervals.

Choose $0<c\le 1$ and nonnegative rational fees $a_t$ with bounded partial sums. Require that the available discounts at each open cell $(n,j)$ be dense in

$$
\left(\sum_{t=n}^{j} a_t,\ c\right).
$$

An empty interval makes no demand. One payment at $t$ simultaneously covers every interval containing $t$. Equivalently one can test only **disjoint ordered intervals**. Even allowing each infinite itinerary its own positive width and budget yields one common width and a single fee schedule. Add the settled and nonempty conditions as before.

For one fixed menu $A$ the answer is simply density on some interval $(1-c,1)$. A sequence approaching one does not suffice. No common finite price grid can work. For each $A$ failing the density test, one funded strategy defeats all markets even when only the diagonal cells must lie in $A$.

[Interval criterion](../Rati/LogicalInduction/CompactBandCriterion.lean) · [Packing by disjoint intervals](../Rati/LogicalInduction/CompactBandPackingIff.lean) · [Stationary obstruction](../Rati/LogicalInduction/CompactBandFixed.lean) · [Agreement of the formulations](../examples/LogicalPriceMenus.lean)

## When prices can err on either side

The gap argument uses a direction of error for each individual claim. If the final value lies between live possibilities, see the [two-sided theorem](LOGICAL_TWO_SIDED.md). With slow evidence the [price game](LOGICAL_PRICE_GAME.md) tracks the entire carried position. The [announcement game](LOGICAL_ANNOUNCEMENTS.md) covers arbitrary rational menus when traders announce an expression before the price is chosen. The answer can [depend on which traders are present](LOGICAL_PRICE_GAME.md#when-must-prices-depend-on-the-traders). Splitting a payoff into two separately traded claims can change what a trader can do.

Run the checked examples with `lake build examples.LogicalPriceMenus examples.LogicalNaming`.
