# Which markets can a learner find?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Unrestricted trading](LOGICAL_UNIVERSAL.md) · [Lean example](../examples/Branching.lean)

Suppose tomorrow's observation will rule out most of the values of one claim. If the reasoner knew **which** values would disappear, it could quote close to the final value today. What if it has to post a price before the observation?

## One claim, four questions

Start with $[0,1]$. In coordinates where today's interval is $[0,1]$, the next bit chooses the left child $[1/8,3/8]$ or the right child $[5/8,7/8]$. Repeat inside the chosen interval. On day $n$ the first $n$ bits are public. [The interval carries exactly this information](../Rati/LogicalInduction/BranchMarket.lean). Today's quote precedes bit $n$.

A family $S$ specifies which infinite histories are possible. An online rule must quote identically on equal public prefixes. On each history it must resist **all trading schedules**, including those chosen with hindsight. Prices and payoffs lie in an Archimedean ordered field. Here are four different requirements on the reasoner.

| Requirement | Exact condition in this model |
| --- | --- |
| For each path there exists a safe market. | [Always](../Rati/LogicalInduction/Branching.lean), even if there is no surviving world in the field. The market may depend on the entire path. |
| There exists one online rule safe on every path in $S$. | [`learnable_iff_countable`](../Rati/LogicalInduction/Branching.lean). $S$ is countable. The wealth guarantee may depend on the path. |
| One online rule has a common finite wealth bound from the start. | [`uniform_iff_splits`](../Rati/LogicalInduction/BranchRank.lean). The family admits a uniform mistake bound, equivalently there is a finite bound on binary splitting depth. |
| One safe rule can compute even the side of today's quote from the prefix. | [`readable_iff`](../Rati/LogicalInduction/BranchProgram.lean). One total computable function $E(i,n)$ generates paths covering $S$. This suffices to compute the full dyadic quote. |

The last row requires a total Boolean program on finite lists. Its agreement with the comparison is required on $S$. Equality with the midpoint counts as right. No general ability to decide comparisons of arbitrary real numbers is presumed.

## Why prices encode predictions

Guess right if the quote reaches the midpoint. A wrong guess admits a unit-risk position gaining at least $1/4$ on every later live world. [`mistake_cost`](../Rati/LogicalInduction/BranchLower.lean) shows that a trader selecting the wrong dates and reinvesting can demand gross wealth at least $(5/4)^j$ for $j$ mistakes since its start. This selection uses hindsight. A safe market has a finite late bound and can therefore make only finitely many mistakes.

Conversely, simulate a predictor on its own answers and quote the midpoint it reaches. A correct prediction keeps both forecasts on the same simulated path. A mistake can move the quote farther, but only finitely many such charges occur on a learnable history. The [quantitative version](#a-price-program-with-a-budget) below gives the actual bound.

A predictor and the finite set of its mistakes reconstruct the entire history. For the converse, [enumerate candidates](../Rati/LogicalInduction/BranchPrediction.lean) and advance one row after each mistake. The predictor makes at most $i$ mistakes on row $i$, counting from zero. For the computable converse, [enumerate all finite seeds](../Rati/LogicalInduction/BranchEffective.lean) and continue each with the prediction program. Every successful path appears after its last mistake.

A **split of depth $d+1$** has a shared prefix followed by two possible bits, both leaving a depth-$d$ split. Every nonempty family supports a split of depth zero. Split dates can be skipped but their intervening observations must agree within each node. This is the mistake-tree idea from [Littlestone's online learning model](https://doi.org/10.1023/A:1022869011914), with queries constrained to occur in time order. Predicting the child with greater remaining depth gives the exact mistake threshold. Bounded mistakes allow an arbitrarily late last error.

## What does a mistake budget cost?

Let $G$ bound **gross wealth** including the initial unit. Throughout, a wealth bound applies to schedules whose cumulative net profit stays at least $-1$ in every live world through the tested horizon. This corresponds to `WealthAt … 0 (G - 1)` in Lean. For every family learnable in at most $d$ mistakes, the optimal universal threshold is

$$G_d=6\cdot5^d.$$

| Mistakes $d$ | Threshold $G_d$ | Maximum net gain at equality |
| ---: | ---: | ---: |
| 0 | 6 | 5 |
| 1 | 30 | 29 |
| 2 | 150 | 149 |
| 3 | 750 | 749 |

Over a [complete ordered field](../Rati/LogicalInduction/BranchSwitches.lean), a budget works for every such family exactly when $G\ge G_d$. Over [the rationals](../Rati/LogicalInduction/BranchEndpointSharp.lean), the corresponding condition is **$G>G_d$**, even restricting attention to families with a primitive recursive predictor. A particular family may be much easier.

### How to calculate the price of a family

At each possible prefix assign reserves $a_L,a_R\ge1$. Their sum $C$ is the required remaining gross wealth bound. Quote fraction $a_R/C$ of the way across the current interval. For each possible next bit $y$ with child reserves $u_L,u_R$, impose both inequalities

$$
a_b\ \ge\ \frac{u_b}{4}+\frac{u_L+u_R}{8}
\begin{cases}
5 & b=y,\\
1 & b\ne y.
\end{cases}
$$

The root sum must be at most $G$. [`finance_iff`](../Rati/LogicalInduction/BranchNecessity.lean) proves these local conditions are exact. A unit-backed position has affine payout, nonnegative at both endpoints. Evaluating the two endpoint bets suffices for every position. For necessity, look back at the best overnight direction each day. Divide $G$ by the product earned so far, then split the remainder at the current quote. Even though the test schedule has hindsight, the resulting reserves depend only on the public prefix.

For a finite horizon, start each leaf at $(1,1)$. [Work backwards](../Rati/LogicalInduction/BranchDemand.lean) taking the largest child demand in each component and at least one for settlement now. These numbers increase with the horizon. [`finance_iff_affordable`](../Rati/LogicalInduction/BranchLimit.lean) takes their suprema over a complete field. Over an incomplete field, `Affordable.slack` uses decreasing rounding margins. The recurrence assumes knowledge of which prefixes have continuations. That information need not be computable.

### Which families make the bound sharp?

With $d$ possible mistakes left, [induction on the horizon](../Rati/LogicalInduction/BranchUpper.lean) bounds each component by $5\cdot 5^d$ and the sum by $6\cdot5^d$. The surprising child spends one mistake, so its demand on either component is at most $5^d$. The predicted child can use the full budget.

Start with left as the previous answer. Allow at most $d$ switches. Split the available reserves five to one in favor of a repeat. At a switch exchange the roles and divide the balances by five. The [switching family](../Rati/LogicalInduction/BranchSwitches.lean) achieves equality over $\mathbb Q$ and also proves necessity. If the opposite side always needs $a$, continuing on the same side requires at least $5a$. Any positive deficit would grow by a factor of at least $8/7$ per step. A switch then gives the induction on $d$.

For a single known path, a budget **below six** exists exactly when constant runs have [bounded length](../Rati/LogicalInduction/BranchEndpointRuns.lean). Over $\mathbb Q$, [exactly six](../Rati/LogicalInduction/BranchEndpoint.lean) is feasible precisely for bounded runs or an eventually constant path. Unbounded runs force the total to equal six forever. Rational reserves then keep one common denominator, so a sufficiently long run forces a zero gap and excludes all future switches. The bit stream which is true exactly on perfect squares has unbounded runs and infinitely many switches. Even with full foreknowledge it misses equality.

Follow a given path until the first error, then repeat the last observed bit. Allow $d$ errors in total. The [reduction](../Rati/LogicalInduction/BranchEndpointSharpReduction.lean) multiplies the entire set of feasible singleton budgets by $5^d$. Applying it to the perfect squares proves the strict rational threshold for every $d$. For $d>0$, remove the original square path. The remaining paths are all eventually constant and primitive recursive. [Every finite subfamily](../Rati/LogicalInduction/BranchEndpointSharp.lean) admits rational prices at equality, while the family as a whole still fails. No finite prefix distinguishes it from the family containing the square path.

## A price program with a budget

On a public prefix of length $n$, simulate the bit predictor for $n+k+1$ further answers. Append each forecast to the simulated input and quote the resulting midpoint. The implementation [reuses each prefix](../Rati/LogicalInduction/BranchProgram.lean) and makes one prediction call per simulated bit. Only observations through the original prefix enter the program.

[`ahead_wealth`](../Rati/LogicalInduction/BranchGuarantee.lean) bounds gross wealth on any path with at most $d$ mistakes by

$$6(1+4^{-k})5^d.$$

The predictor need not know $d$. Each quote is at least a sixth of the current width from either edge. A wrong prediction costs at most a factor of five. On a correct step, the [price correction](../Rati/LogicalInduction/BranchLookahead.lean) in endpoint units is at most $4^{-(n+k)}/12$. The extra reserves pay for all such corrections. [`compiler_iff`](../Rati/LogicalInduction/BranchCompiler.lean) proves that for a given $d$ and rational $G$ a single choice of $k$ covers **every computable predictor** exactly when $G>6\cdot 5^d$.

Run `lake build examples.Branching`. On the alternating test path [the learner](../examples/Branching.lean) moves from candidate 0 to 1 to 2, then stays there. The first three rational quotes are $1/4,53/64,717/1024$. On that row, the certified net cap falls from 299 to $4843/32$ with three extra simulated bits. These bounds apply at every horizon to every schedule meeting the unit loss constraint. They do not estimate the profit of a particular trader.

[A general selector](LOGICAL_SUPERVISION.md#selecting-a-safe-expert-on-general-evidence) extends the countable case beyond this binary example. With the full evidence sets available through today, every countable family of individually priceable streams admits a common online rule. Its tests may be noncomputable.

## When separate guarantees cannot be combined

* The family of **all** paths with finitely many true bits is easy for a computable predictor that always says false. Every finite prefix can occur, so [no uniform mistake bound exists](../examples/Branching.lean).
* In [`Effective.separation`](../Rati/LogicalInduction/BranchSeparation.lean), the first true bit identifies a program to contradict forever. Each individual path is computable. With the whole assignment as side information one mistake suffices. There is no single computable generator covering all paths.
* In [`Listing.separate`](../Rati/LogicalInduction/BranchJoint.lean), **a primitive recursive list generates exactly the family**. For each pair of program and proposed bound, [try a bounded simulation](../Rati/LogicalInduction/BranchListing.lean) and force one more error than the bound. Incomplete trials emit all false. Each successful trial has the same marker and continuation at every sufficient timeout. Seeing the first true bit therefore identifies the path mathematically. A computable rule succeeds pathwise and another rule has a common wealth bound. No total computable comparison program achieves the two together.

## Does the adversary need hindsight?

For the all-path impossibility, [two fixed causal strategies suffice](../Rati/LogicalInduction/BranchCausal.lean). Let the next bit be contrary to the midpoint comparison after each quote. Every online price rule induces a unique such history. When the comparison is computable, the history is computable too. A trader can reconstruct the previous bits from the quote tape. Taking the contrary side risks one now and earns at least $1/4$ on every later live world. The cumulative profit floors are $n/4-1$ with fixed unit risk per order and $(9/8)^n-2$ with growing stakes. Both have overall downside at most one.

This argument uses a discontinuous comparison **after** publication. [The endogenous market maker](LOGICAL_ENDOGENOUS.md) protects a prescribed class of continuous responses with different exposure and timing.

[Noisy readings](LOGICAL_PRECISION.md) still support an exact causal obstruction. [Delayed supervision](LOGICAL_SUPERVISION.md) asks how long the learner must wait to measure a loss that is equivalent to safety.
