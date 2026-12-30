# How should an inductor combine price forecasts?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Trading criterion](LOGICAL_UNIVERSAL.md) · [Learning losses](LOGICAL_SUPERVISION.md) · [Binary evidence](LOGICAL_BRANCHING.md)

A learner has two price rules. One protects against every trading schedule on the history that occurs. The other might be exploitable. Can the learner post one price today, without knowing which expert will succeed, and still give traders only a bounded opportunity?

**Yes, with a price for uncertainty about the expert.** In the [binary model](LOGICAL_BRANCHING.md#one-claim-four-questions), if a rule with prior share $p>0$ guarantees gross wealth at most $G$, a pool of finitely many rules guarantees $G/p$ on that history. The pool needs neither $G$ nor the identity of the successful rule. [Two experts](#two-experts-and-a-sharp-price-for-the-prior) already make the factor $1/p$ sharp for this pooling rule.

Throughout, assume live evidence and an Archimedean ordered field. A gross cap includes one unit of initial wealth. We test every trader whose cumulative net profit stays at least $-1$ at **every** date through the tested horizon, in **every** world then possible. Use `GrossAt` for a bound at one horizon and `WealthAt` with net cap $G-1$ for a bound at all horizons. The distinction from [asymptotic safety](LOGICAL_UNIVERSAL.md#which-trader-gets-to-challenge-the-market) matters even on a single claim.

## How to update a weight

Let $p_i(q)$ price the finite share portfolio $q$ and let $v_w(q)$ be its payoff. Suppose $b$ is any floor for that payoff on $W_i$. What fraction $r$ of tomorrow's price above the floor can be paid for at today's price?

$$
0\le r,\qquad r\big(p_{i+1}(q)-b\big)\le p_i(q)-b.
$$

Require this for **every** $q,b$. Using zero shares and $b=-1$ gives $r\le 1$. If the current price respects floors, $r=0$ always works. Take the greatest such $r_i$ when it exists. [The discount theorem](../Rati/LogicalInduction/UniversalDiscount.lean) gives another way to test it. For every holding with downside at most one and nonnegative overnight return $\Delta p_i(q)$, require $r_i(1+\Delta p_i(q))\le1$. This charges the best overnight reinvestment available to an opponent.

Define $u_0=1$ and $u_{i+1}=u_i r_i$. A [funding certificate](../Rati/LogicalInduction/UniversalFunding.lean) with credit $a$ consists of nonnegative weights satisfying

$$
\begin{aligned}
u_{i+1}(p_{i+1}(q)-b)&\le u_i(p_i(q)-b),\\
a(v_w(q)-b)&\le u_i(p_i(q)-b)\qquad(w\in W_i).
\end{aligned}
$$

The two lines cover holding overnight and settling now. The first line makes marked wealth times the reserve nonincreasing. The second pays for actual wealth in every possible world. Credit $1/G$ therefore certifies gross cap $G\ge1$. The construction only needs the first line and a **single** settlement test at date $n$ to certify a cap at that date.

Conversely, suppose prices respect all floors on every date and the greatest fractions exist. With the weights just defined these tests are exact, both [at one date](../Rati/LogicalInduction/UniversalSettlement.lean) and [over all dates](../Rati/LogicalInduction/UniversalFundingExact.lean). This gives a test of an entire trading history in terms of adjacent quotes and the current settlement opportunity.

## Why the pool is protected

For a finite family of such markets let $\pi_j\ge0$ sum to one. Weight expert $j$ by $\pi_j u_{j,i}$, and publish

$$
\bar p_i=\frac{\sum_j\pi_j u_{j,i} p_{j,i}}{\sum_j\pi_j u_{j,i}}.
$$

Each weight only charges **completed** nights. The two certificate inequalities are linear in the weights and weighted prices. Multiply each by its prior, add, and apply the previous argument. If expert $j$ has gross cap $G_j$ give it credit $a_j=1/G_j$. An expert with no such guarantee can receive zero credit. Whenever the combined credit is positive,

$$
G_{\rm pool}\le\frac{1}{\sum_j\pi_j a_j}.
$$

A positive credit also keeps the denominator of the price formula positive through the protected horizon. The [all-date theorem](../Rati/LogicalInduction/UniversalPool.lean) and [single-date theorem](../Rati/LogicalInduction/UniversalSettlement.lean) concern the same pool. In the second theorem **the credited experts may change with the horizon**. The credits describe a comparison in hindsight and do not enter the published prices.

## What if the optimal weight is missing?

[Order completeness](../Rati/LogicalInduction/UniversalDiscount.lean) suffices for the greatest fraction. So do [finitely many payoff profiles on each date](../Rati/LogicalInduction/UniversalFiniteDiscount.lean), even with an infinite claim language. The latter proof reduces the constraints to a finite menu of affine gambles.

Over any incomplete field choose a nonempty $S\subseteq[1/2,2/3]$ with no supremum in the field. The [counterexample](../Rati/LogicalInduction/UniversalFundingGap.lean) uses a single claim paying its own world coordinate, with prices $1,0,0,\ldots$ and evidence

$$
W_0=\bigcup_{t\in S}[-1,1/(1-t)],\qquad
W_i=\bigcup_{t\in S}[-1,4t-1]\quad(i\ge1).
$$

Gross wealth is bounded by four. A normalized reserve certificate at four would give a supremum of $S$. In an Archimedean field exactly the gross budgets **strictly above** four admit such certificates.

There is an [exact replacement with slack](../Rati/LogicalInduction/UniversalFundingApprox.lean). For arbitrary live evidence, gross cap $G\ge1$ holds if and only if every $H>G$ has a normalized certificate with credit $1/H$. For an overhead $L>1$ set

$$
A_i=L-(L-1)2^{-i},\qquad D_i=A_{i+1}/A_i.
$$

Try fractions $1,D_i^{-1},D_i^{-2},\ldots$ in order, taking the first feasible one or zero if none works. Each step loses at most a factor $D_i$ against any feasible fraction. The cumulative factor through date $n$ is $A_n<L$. The reserve on date $n$ uses only prices through $n$ and evidence strictly before $n$.

The [grid search](../Rati/LogicalInduction/UniversalFundingApproxRates.lean) can be executed given a decision procedure for each trial and a proof that some trial succeeds. [A finite wealth bound from day zero](../Rati/LogicalInduction/UniversalFundingApprox.lean) ensures a hit on every live night. This leaves a genuine computational question on arbitrary unprotected experts, where zero might be the only feasible fraction.

### Pooling with an arbitrarily small overhead

The same approximation works for a finite family of experts. Assume each expert respects all payoff floors on each date and use nonnegative priors $\pi_j$. Multiply each prior by that expert's grid reserve before averaging prices. If the experts earn credits $a_j$ at horizon $n$ and $\sum_j \pi_j a_j>0$, the [gross cap](../Rati/LogicalInduction/UniversalPoolSlack.lean) is at most

$$A_n\frac{\sum_j \pi_j}{\sum_j \pi_j a_j}.$$

In particular, normalize the priors to sum to one. Suppose that at each horizon some expert with prior at least $p>0$ has gross cap $G\ge1$. The expert can change with the horizon. The same online pool has gross cap $LG/p$ at all horizons. It uses earlier evidence and prices through today. The learner fixes $L>1$ in advance and needs no knowledge of $p$, $G$ or the credits. No completeness assumption on the field is needed.

For a countable family and a qualitative safety guarantee, [selection by prefix tests](LOGICAL_SUPERVISION.md#selecting-a-safe-expert-on-general-evidence) also allows experts with unsafe early prices.

## Two experts and a sharp price for the prior

A [general start-date theorem](../Rati/LogicalInduction/UniversalStart.lean) gives the condition for some finite cap starting on date zero. The market must be safe, and every date must have some finite one-day depth. The early depths may depend on the date. On intervals of positive radius this additional condition is strict interiority. [Repair](../Rati/LogicalInduction/UniversalInterior.lean) replaces an endpoint or out-of-range submission by the midpoint. It leaves an already protected path unchanged. Every safe path on the binary tree becomes protected from day zero.

For the two endpoints of today's interval, let $f_i^-(p)$ and $f_i^+(p)$ be the barycentric coordinates of $p$. They sum to one. Successive quotes on the binary tree have [greatest overnight fraction](../Rati/LogicalInduction/BranchDiscount.lean)

$$
r_i=\min_{b\in\{-,+\}}\frac{f_i^b(p_i)}{f_i^b(p_{i+1})}.
$$

Both coordinates are measured on **today's** interval. The next interval lies strictly inside today's, so the denominators are positive. For an interior market, the reciprocal of the least possible gross cap at horizon $n$ is [exactly](../Rati/LogicalInduction/BranchStanding.lean)

$$
u_n\min\{f_n^-(p_n),f_n^+(p_n)\}.
$$

Thus [the online pool](../Rati/LogicalInduction/BranchPool.lean) can give an explicit guarantee on every history admitting a positively weighted safe expert, even one whose early quotes need repair.

Take the two rules $c_i\pm(2/3)r_i^{\rm band}$ where $c_i$ is the midpoint and $r_i^{\rm band}$ is the interval radius. On the always-left history, the left forecast has least uniform gross cap six. With prior $p>0$ on the left rule, the [least uniform gross cap of the pool](../Rati/LogicalInduction/BranchPoolSharp.lean) is exactly $6/p$. Putting zero on the left gives no finite cap. This proves sharpness for this rule. It does not imply that every algorithm must pay the same overhead.

With equal priors [Lean checks](../examples/BranchPool.lean) the first four prices

$$
\frac12,\quad\frac15,\quad\frac{23}{136},\quad\frac{347}{2080}.
$$

On date one the reserve is $5/8$, the smaller endpoint coordinate is $3/10$, and their product is $3/16$. The sharp gross cap on that date is $16/3$. Over all dates it is $12$.

Run `lake build examples.BranchPool` to check the prices and both optimality statements.
