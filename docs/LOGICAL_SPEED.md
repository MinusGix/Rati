# How fast can a trader force a gain?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Effective traders](LOGICAL_TRADERS.md) · [Reading a signal](LOGICAL_SIGNALS.md)

Each day $n$ a fresh bit is offered for sale at $P_n(n)$. It may still pay zero or one. By tomorrow every possible world agrees it pays one. Market and trader both use rational numbers. The trader can order any signed amount of the new bit.

| What can control the order? | Result from one unit of capital |
| --- | --- |
| A program receiving the date | Safety has an exact criterion in terms of the rate at which prices approach one. |
| The entire past | Any prescribed countable family can be protected simultaneously. |
| Today's discount, uniformly continuously for each past | The same protection holds. A single such rule cannot force a peak above one by any deadline. |
| Today's discount, locally constantly on rational histories | For $T>0$, every rational peak **below** $T+1$ can be forced by a primitive recursive rule in $T$ days. |
| Today's discount, unrestricted | The exact peak $T+1$ is attainable. |

In the last two rows a single rule can force all large targets $H$ in order $H\log\log H$ days. A common linear deadline for every target is impossible. [Many deadlines](#many-deadlines) gives the precise statement, including irregular deadlines.

## Why peaks matter

Write $d=1-P_n(n)$ for the discount, $a$ for today's order and $C$ for capital on the history where all previous bits pay one. The gross marks are

$$C'=C+ad,\qquad F=C'-a.$$

Tomorrow's opening capital is $C'$. Only the mark $F$ disappears. **Solvency** means that both marks are nonnegative on every valid history. **Forcing** a target by $T$ means that on every tape of $T$ discounts, the opening capital or some mark reaches the target.

A very large $F$ may disappear before the next trade. The usual logical induction test counts this as upside because the world giving that mark was still possible on that date. These results concern that definition. They do not guarantee gains that can be withdrawn and kept in the surviving world.

[`Game`](../Rati/LogicalInduction/EffectiveTraderGame.lean) defines the game. [`Game.exploits`](../Rati/LogicalInduction/EffectiveTraderPlay.lean) proves the connection to the stream profit definition. The namespace prefix is `Rati.LogicalInduction.Universal.Effective.Diagonal`.

## What a safe quote must conceal

For orders $a_n$ computed just from the date, [`criterion`](../Rati/LogicalInduction/EffectiveTraderRates.lean) gives an equivalence for a fixed price path with unit diagonal quotes. It is safe against every computable sequence of these orders exactly when

1. the partial sums of $d_n$ have a common upper bound, and
2. **no computable strictly increasing** $f$ satisfies $d_{f(k)}\le4^{-k}$ for every $k$.

Buying one each day forces the first condition. If such an $f$ is available, short $2^k$ on the selected dates. The losses on true outcomes have bounded sum, while the possible marks on false outcomes are unbounded. In reverse, finite total discount controls [solvent long positions](../Rati/LogicalInduction/EffectiveTraderDiagonal.lean). An unbounded computable short schedule with bounded cost yields a [fast selection](../Rati/LogicalInduction/EffectiveTraderSubsequence.lean).

A sharper way to read the second condition is `ceiling_iff`. For **each** program enumerating sound lower bounds on the diagonal quotes, there is some $b<1$ such that all its reports about sufficiently late dates are at most $b$. It may report many bounds per date or skip dates. Yet the actual quotes converge to one. Even along any unbounded computable sample the strict lower cuts of the quotes cannot be uniformly enumerable.

An [explicit discount sequence](../Rati/LogicalInduction/EffectiveTraderSpikes.lean) makes the asymmetry concrete. Start date $n$ with mass $2^{-n-2}$. For every program code $e<n$, add $2^{-e-2}$ if that program on input $e+2$ returns $n$. A code pays at most once. The total is at most one, and every computable increasing selector defeats its own proposed rate. Each discount is positive and below $1/2$. A primitive recursive increasing approximation stabilizes separately at every date. The lower cuts of these discounts are enumerable, the upper cuts are not.

The criterion only covers trading the new claim on its observation date. [`rates_complete`](../Rati/LogicalInduction/EffectiveTraderRates.lean) separately proves that some market satisfying the core logical induction properties and safe against **all** computable finite portfolios meets both conditions.

### Past prices

Allow a forecast to depend arbitrarily on the entire previous price tape. For any countable collection of forecasters and selectors, [`past_selection_exists`](../Rati/LogicalInduction/EffectiveTraderPastDates.lean) supplies a market with the core properties and protection against computable portfolios. On any registered selection where a registered forecast takes arbitrarily small values arbitrarily late, there are arbitrarily late selected dates on which it is small and the actual discount exceeds **any prescribed positive multiple** of its value. The result includes rational linear combinations of the registered forecasts. The comparison is made along the resulting market's own history.

## One deadline

Let $r$ be the number of trades left. The pricing adversary can use $d=1/(r+1)$. Then

$$rC'+F=(r+1)C.$$

Iterating this identity pays for every discarded mark and the final capital. Solvency implies that none can exceed $(T+1)b$ from opening capital $b$.

For the matching strategy take $K=(T+1)b$. Until a hit, maintain $C\ge K/(r+1)$. If $d\le1/(r+1)$, sell $K$ shares. The true branch remains solvent and the false mark reaches $K$. Otherwise buy $K/r$ shares. Both marks are solvent and the true capital reaches at least $K/r$ for the next round. Stop on a hit.

[`Horizon.scaled_iff`](../Rati/LogicalInduction/EffectiveTraderHorizon.lean) proves the sharp bound. The [rule is primitive recursive](../Rati/LogicalInduction/EffectiveTraderHorizonProgram.lean) for fixed capital and horizon. Equality for positive capital and horizon [requires a discontinuity](../Rati/LogicalInduction/EffectiveTraderEndpoint.lean) at just the first fair discount. Immediately below it the order must be strongly negative and immediately above it strongly positive.

## Many deadlines

A deadline function $T:\mathbb N\to\mathbb N$ assigns a time to each target $2^k$. Call it attainable if a **single** solvent rule from one unit hits all these targets on every tape by $cT(k)$ for one positive integer $c$. Targets need only be hit once. No monotonicity or computability of $T$ is assumed.

[`Game.anytime_iff`](../Rati/LogicalInduction/EffectiveTraderAnytime.lean) says that attainability is equivalent to both of the following, for some fixed natural numbers $B,C$.

* **Each deadline is feasible.** For every $k$, $2^k\le B T(k)+1$.
* **Fast targets are sufficiently sparse.** For each integer $r\ge1$, at most $2^{Cr}$ indices satisfy $T(k)\le r2^k$. In Lean the bound applies to every finite subset of those indices.

The first condition is exactly the one-deadline obstruction up to a common factor. The second captures how hard it is to keep trading toward larger targets without spending the capital needed later.

For nondecreasing positive integer overheads $u(k)$ with $T(k)=u(k)2^k$, [`anytime_iff_growth`](../Rati/LogicalInduction/EffectiveTraderScales.lean) simplifies the test to

$$\exists C\ \forall k,\quad k+1\le 2^{C u(k)}.$$

Thus the optimal order in this class is $H\log\log H$ for large targets. A primitive recursive rule `racer` meets target $2^k$ by $40\cdot2^k(1+\lfloor\log_2(k+1)\rfloor)$. Rounding arbitrary targets up to a power of two costs a bounded factor. A sparse set of targets can have better deadlines, which is why the general test counts them.

### The cost of continuing

[`Reserve.step`](../Rati/LogicalInduction/EffectiveTraderReserve.lean) is the key lower bound. Suppose every history with its peak below $H/\varepsilon$ retains true capital at least $L\le1$. A rule forcing $H\ge2$ within $N$ steps must retain at least $L+\varepsilon$ whenever its peak is below $H$, provided $\varepsilon>0$ and

$$\varepsilon(1+4/H)^N\le1.$$

Otherwise the adversary can start with $x=\varepsilon$ and quote $d=2x/H$, growing $x$ by the factor $1+4/H$ each round. With capital below $L+x$, solvency and the future requirement prevent either a hit in the false branch or growth of true capital to $L+x'$ on the next step. Continuing contradicts the deadline.

Among targets due within $r$ times their size, [pack exponents](../Rati/LogicalInduction/EffectiveTraderDeadlines.lean) at least $8r$ apart, ignoring the first three. Moving backward through this list charges a reserve of $2^{-8r}$ for each one. Opening capital one bounds the list length. Accounting for skipped indices gives at most $2^{12r}$ indices before incorporating any common slowdown.

### How to spend the reserves

A [single phase](../Rati/LogicalInduction/EffectiveTraderPhase.lean) from $1+2^{-a}$ keeps at least one unit on the true history while forcing $H$ within $2H(a+1)$ steps. Sell $H$ and stop when $Hd\le C-1$. Otherwise buy $C$ shares. Before a hit the fraction $(C-1)/C$ doubles within each $2H$ purchases, and it cannot reach one.

[Schedule one phase per time scale](../Rati/LogicalInduction/EffectiveTraderPlan.lean) after normalizing each deadline to at least its target. In scale $t$ take the largest $k\le t$ due by $2^{t+1}$, using zero if there is none. For $r=2^{t-k}$ choose $a=(2C+2)r$, where $C$ now denotes the sparsity constant. At a fixed ratio $r$ there are at most $1+2^{2Cr}$ such phases. Their reserves over all ratios sum to at most one. Run the [phases in series](../Rati/LogicalInduction/EffectiveTraderSeries.lean) at half stakes, doubling the requested targets. This gives a common slowdown $8(2C+3)(B+1)$.

## What continuity buys

**Uniformity in today's quote.** For each fixed valid past and accuracy there must be a positive radius working for every current discount in $[0,1]\cap\mathbb Q$. Different pasts may have unrelated radii. [`regular_iff_feature`](../Rati/LogicalInduction/EffectiveTraderUniform.lean) identifies this condition with uniform order approximation by continuous features. [`regular_iff_policy`](../Rati/LogicalInduction/EffectiveTraderUniformClosure.lean) gives a second characterization. For every $\varepsilon>0$ some adaptive policy approximates cumulative profit to within $\varepsilon$ on every unit market, date and then-possible world. The policy can trade other claims. Comparing its two current marks recovers the quantity on the new bit.

`regular_with_policies` protects any prescribed countable family of such rules alongside countably many adaptive policies, computable schedules and the core logical induction properties. For the single-rule deadline obstruction there is a [weaker one-sided condition](../Rati/LogicalInduction/EffectiveTraderNeutral.lean). On each fixed past, small increases of discount must cause uniformly small upward changes in orders. Downward jumps are allowed. Even without solvency no such rule forces a target above opening capital by a fixed deadline.

**Pointwise continuity on rational histories.** A rule can instead be constant on some neighborhood of each individual rational tape. The radius can depend on today's discount. [`local_horizon_iff`](../Rati/LogicalInduction/EffectiveTraderBoundary.lean) gives the strict threshold in the table. A locally constant primitive recursive rule `localRacer` reaches $2^k$ by $80\cdot 2^k(1+\lfloor\log_2(k+2)\rfloor)$ and exploits every market with unit diagonal quotes.

The [rounding trick](../Rati/LogicalInduction/EffectiveTraderRounding.lean) is specific to rationals. With error budget $q>0$ choose the first rational $e$ in a fixed coding for which

$$2\big(f(s,e)(d-e)\big)^2\le q^2.$$

The actual discount is a candidate. Equality is impossible for rational data, so every decision in the finite search is stable in a neighborhood of $d$. [Simulate the original rule](../Rati/LogicalInduction/EffectiveTraderLocal.lean) on the rounded history, sharing a summable allowance across rounds. Scaling compensates for the extra opening capital. [`anytime_prim_iff` and `anytime_comp_iff`](../Rati/LogicalInduction/EffectiveTraderLocalDeadlines.lean) show that for deadlines of the corresponding complexity, local constancy and that complexity impose no extra asymptotic restriction.

The [signal problem](LOGICAL_SIGNALS.md) restricts the questions a trader may ask about the current quote. There, even a discontinuous test can be safe if its answers recur in the right intervals.
