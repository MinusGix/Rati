# What does it cost to answer a question about today's price?

Suppose a critic learns whether the discount on today's claim is less than $1/(n+1)$. Every claim will eventually be proved true. Can the market protect itself?

**Even the full schedule of proof dates does not decide this.** Split the claims into consecutive blocks of sizes $1,2,4,\ldots$ and prove a whole block on the day after its last observation. Let a world describe the claims that fail, all in a single block. Compare two rules.

| Possible failures | What the critic can buy with one unit at risk | Cost of the harmonic thresholds | Protection |
| --- | --- | --- | --- |
| Any subset of a block | One unit **per block**, split as desired | $1+1/2+1/4+\cdots$, sharp bound $2$ | Yes |
| At most one claim | One unit **per date** | $1+1/2+1/3+\cdots$, unbounded | No |

The difference comes from the possibility of **simultaneous losses**. In the second row the critic can diversify across the whole block. The two models even agree on every individual claim's possible payoffs on every day. The [block calculations](../Rati/LogicalInduction/EffectiveLoadBlocks.lean) and [`same_proofs`](../examples/LogicalFrontier.lean) verify the comparison.

## The exact test

Use rational prices and payoffs. The set $W_n$ of plausible worlds shrinks with $n$. Every claim pays in $[0,1]$. On date $n$ the observed claim $q_n$ has a possible loss of $u_n\in(0,1]$ from face value. It pays at least $1-u_n$ on $W_n$ and attains that minimum there. Suppose each observed claim is eventually certified at one and some world survives all dates.

Before choosing today's orders a critic sees the entire past and the value $s_n(1-P_n(q_n))$. The function $s_n$ and its output type can be arbitrary. This answer may choose the whole finite list of orders, including positions in other claims. The sizes can also use the usual continuous price expressions. There is no bound on size shared across dates or readers. The signal schedule and the observed claims are fixed in advance. The [stationary and dialogue results](LOGICAL_SIGNALS.md) also treat other ways of choosing questions.

Normalize the discount by $u_n$. An observed unit of normalized loss in world $w$ is

$$L_i(w)=\frac{1-\operatorname{eval}(w,q_i)}{u_i}.$$

Only worlds still plausible on day $i$ or later matter. For a nonnegative sequence $a$, define its **cost** by testing all rational quantities $x_i\ge0$ with

$$\sum_{i\le n} x_i L_i(w)\le 1 \qquad(n\ge 0,\;w\in W_n).$$

Cost is finite if there is **one** bound on $\sum_{i<N}x_i a_i$ for all such positions and all $N$. The Lean definitions [`Feasible`, `Cost` and `Windows`](../Rati/LogicalInduction/EffectiveLoad.lean) only use finite sums.

**[`Load.protects_iff`](../Rati/LogicalInduction/EffectiveLoadCriterion.lean).** Every countable family of these policies admits a common market of unit prices avoiding exploitation if and only if there exist

* one rational $0<c\le1$,
* nonnegative $a_i$ of finite cost, and
* for each $i$, an answer attained by $d\mapsto s_i(u_i d)$ densely on the rational interval $(a_i,c)$.

Dense means every nonempty open subinterval contains a point giving that answer. The answer can vary with $i$. An empty interval imposes no requirement. A finite number of exceptional dates never changes the test.

If the test fails, **one policy defeats every rational market**, even with quotes outside the unit interval. So protecting each rule separately already implies simultaneous protection of any prescribed countable family. The market may depend on that family. For a countable language, [`Moving.Protects.complete`](../Rati/LogicalInduction/EffectiveSignalComplete.lean) adds the core logical induction properties and any countable set of fixed traders. None of these existence statements supplies a computable market.

### Consequences for particular questions

Write $b_i=t_i/u_i$ for a normalized threshold and number the binary digits after the point starting at zero.

| Signal on day $i$ | Criterion |
| --- | --- |
| Discount below $t_i$ | Some $c>0$ makes $b_i\,\mathbf 1_{0<b_i<c}$ have finite cost |
| Same, $b_i\ge0$ and $b_i\to0$ | $b$ has finite cost |
| Digit $k_i$ of the discount | $2^{k_i+1} u_i$ is bounded |
| A fixed function of the **normalized** discount | [The interior condition](LOGICAL_SIGNALS.md) |

For a threshold the signal is constant on an open interval exactly when the threshold is outside it, endpoints included. Digit cells have normalized width $1/(2^{k_i+1}u_i)$. If that width gets arbitrarily small, removing left pieces that tend to zero cannot keep any common positive interval inside a cell. These are [proved for overlapping losses](../Rati/LogicalInduction/EffectiveLoadExamples.lean).

When every observed claim is proved true tomorrow, the only possible loss in each sum is today's. Then $0\le x_i\le1$ is the entire feasibility test. Finite cost reduces to bounded partial sums. [`Moving.Width.protects_iff`](../Rati/LogicalInduction/EffectiveMovingCriterion.lean) gives this case directly.

* At unit width the dyadic thresholds $2^{-i}$ work and the harmonic thresholds fail.
* If $u_i=1/(i+1)$, the harmonic threshold works. Its normalized value is always one.
* The thresholds $2^{-i}/(i+1)$ work at unit width but fail at width $2^{-i}$. See [`dyadic_reversal`](../Rati/LogicalInduction/EffectiveMovingExamples.lean).

## Why the two directions agree

### Trading when there is no window

[Normalize each claim](../Rati/LogicalInduction/EffectiveMovingWidth.lean). One normalized share trades $1/u_i$ original shares. The resulting price can be negative, so the attack must handle arbitrary rational discounts.

At stage $k$, after $k$ sales, take the right endpoint $c_k=2^{-(k+1)}/(k+1)$. On date $i$ find the first multiple of $2^{-i}$ above which one label is dense up to $c_k$. Use the preceding mesh point, floored at zero, as the left endpoint $f_{ki}$. The error in this search is at most one mesh step. [`windows_iff_floor`](../Rati/LogicalInduction/EffectiveLoadCostStake.lean) shows that the window condition holds exactly when **some** row of $f$ has finite cost.

If every row has unbounded cost, select one feasible position $x$ for which **every** row has unbounded weighted partial sums. The proof mixes countably many witnesses with geometric weights, starting witness $j$ no earlier than day $j$ so that each quantity is a finite rational sum. Even allowing a different good stage $k$ for every feasible $x$ gives no weaker test.

Skip zero floors. At a positive floor every label misses some open interval inside $(f_{ki},c_k)$. Use that gap for a continuous transition between selling $k+1$ shares at a small discount and buying $x_i$ at a large one. The actual label never puts the quote inside its own gap.

* All purchases together can lose at most one from face value. Sales cost at most $2^{-(k+1)}$ each in the worst case. [Total downside is at most two](../Rati/LogicalInduction/EffectiveLoadGate.lean).
* At a sale there is a world realizing the current minimum, giving a growing peak. If sales stop, the remaining purchases earn the unbounded weighted sum less bounded losses. For every target there is a deadline independent of the price path.

The argument does not use later settlement. Choosing the gaps and the common position is a mathematical existence proof. The [computability questions](LOGICAL_TRADERS.md) require separate hypotheses.

### Covering the missing intervals

A **dated world** $(t,w)$ with $w\in W_t$ covers observation $i$ by $L_i(w)$ if $i\le t$, and by zero otherwise. Give these rows nonnegative rational weights. A cover of $a$ provides at least $a_i$ at each requested coordinate. This explains the block example. One dated world can cover the whole block precisely when all its claims can fail together.

On a finite set of observations the [packing and covering bounds agree](../Rati/LogicalInduction/EffectiveLoadCover.lean). The packing value is at most $B$ exactly when, for **every** rational $H>B$, some finite list of rows of total weight $H$ covers the requests. Equal weights with repetitions suffice.

Here is the constructive part of the argument. Choose $B<D<H$. For any nonnegative test vector a row must pair at least as well with it as $a/D$ does, or scaling the test vector would contradict the packing bound. Test with the positive cumulative deficits of the average so far. [The sum of their squares](../Rati/LogicalInduction/EffectiveLoadCoverAverage.lean) grows by at most the number of coordinates per step. Eventually the extra allowance between $D$ and $H$ absorbs the error. This proof avoids compactness of the set of worlds.

Slack is necessary. In the [two-claim example](../Rati/LogicalInduction/EffectiveLoadCoverGap.lean), a single world can approach two simultaneous full losses arbitrarily closely. None attains both. The maximum packing value is one and the possible cover weights are exactly $H>1$. Every claim settles within two days.

For infinitely many observations one more condition enters. Call the tails **uniformly small** if for every $\varepsilon>0$ there is a date $m$ such that

$$\sum_{m\le i<N} x_i a_i\le\varepsilon$$

for **all** feasible $x$ and all $N\ge m$. [`countable_duality`](../Rati/LogicalInduction/EffectiveLoadDual.lean) proves that a packing bound $B$ and uniformly small tails are equivalent to countable covers of budget $H$ for every $H>B$. Each coordinate has a finite witnessing prefix. In one direction, cover a finite prefix, then a succession of intervals with geometrically decreasing budgets. In the other, wait until the first finitely many rows have expired. Only the small remainder can pay for later trades.

### Why a reusable cover protects prices

Use the graded market for ordinary adaptive policies as in the [signal construction](LOGICAL_SIGNALS.md#how-to-protect-a-countable-family). For the normalized claims, blend toward a fixed reference paying one until discounts are at most $c/2$. Call these prices $X_i$.

After ignoring finitely many observations, the [interval covers](../Rati/LogicalInduction/EffectiveLoadIntervals.lean) of $2a$ have total active mass $m_i\le c/2$. During one interval keep the same mixture, removing each row after its date. Write $v_j$ for its valuation and $\lambda_j$ for its weight. Set

$$Y_i=\frac{X_i+\sum_{j\;\text{active}}\lambda_j v_j}{1+m_i}.$$

The discount now lies in $[a_i,c]$. The dense answer can be chosen before current orders. With those orders fixed, round the quote into the chosen answer with summable errors in profit. [`TailWindows.protects`](../Rati/LogicalInduction/EffectiveLoadExistence.lean) implements this using the existing compiler.

Why is the price change affordable even if $\sum_i m_i$ diverges? For the same orders and any world $w$, the change in day profit satisfies

$$g_Y(w)-g_X(w)=-\sum_{j\;\text{active}}\lambda_j g_Y(v_j).$$

For a solvent trader add a fixed reserve to make marked capital nonnegative. [The identity telescopes](../Rati/LogicalInduction/EffectiveLoadSchedule.lean) over each interval. Removing expired nonnegative balances is free. Only adding rows needs a budget. The trader's prior wealth at these dates may itself be unbounded. [A decreasing fraction of its orders](../Rati/LogicalInduction/EffectiveMovingStake.lean), computed from past marks, keeps the entry charges bounded while retaining unbounded peaks. [Summation by parts](../Rati/LogicalInduction/EffectiveMovingTransfer.lean) preserves the risk bound. Hence an exploit of the published market would give one against the underlying adaptive market.

## Which assumptions do the work?

* **Eventual proof implies renewal.** After any finite position, wait for all its claims to settle. The entire unit of risk becomes available again.
* **Partial renewal implies uniformly small tails for every finite cost.** Suppose for some fixed $r>0$ every feasible prefix eventually frees at least $r$ units in every remaining world. Start with a position within $r\varepsilon$ of the best possible return, wait, then append $r$ times any feasible continuation. Its unscaled return cannot exceed $\varepsilon$. [`Cost.tails`](../Rati/LogicalInduction/EffectiveLoadRenewal.lean) proves this over the rationals.
* **Both implications are strict.** In the [residual model](../Rati/LogicalInduction/EffectiveLoadResidual.lean) each world has at most one failure. Today's minimum is zero. From tomorrow onward it is $r$. For $0<r<1$ the claim never approaches certainty, yet the exact recoverable fraction is $r$. At $r=0$ renewal fails, but all costs still have uniformly small tails. [`persistent`](../examples/LogicalFrontier.lean) recovers the same test as for next-day proof.
* **A surviving world can sometimes be dropped.** For the language consisting only of the observed claims with unit widths, every finite portfolio eventually pays face value under settlement. [`direct_iff`](../Rati/LogicalInduction/EffectiveLoadCriterion.lean) works even if the intersection of all $W_n$ is empty. With additional securities a common reference respecting all daily portfolio bounds is used by the positive construction.

The [general statements](../Rati/LogicalInduction/EffectiveLoadCriterion.lean) separate the directions. A window of finite cost is necessary without any promise of future proof. Uniformly small tails for one such window suffice with a surviving world paying one on all observed claims. [An exact price with shared permanent risk](LOGICAL_SPREAD.md#one-price-and-the-spread) can be protected even when no such tail control holds. The price difference between two claims obeys the earlier test.
