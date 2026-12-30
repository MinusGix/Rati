# When does logical closure make a market impossible?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Unrestricted trading](../Rati/LogicalInduction/Universal.lean) · [Distinctions between inputs](LOGICAL_RECORDS.md)

A **profile** is the vector $v_w$ of all claim payoffs in world $w$. Two worlds with the same profile give identical profits to every portfolio. Adding conjunction can preserve every distinction between worlds and still destroy every safe market.

For the effect of a derived name when the market must also publish its price see [pricing a new claim](LOGICAL_NAMING.md).

## A sharp criterion for shrinking evidence

Let the plausible sets $W_n$ decrease. Work over an Archimedean ordered field, including the rationals. Each claim has its own absolute bound on $W_0$. A gamble is cash plus a finite signed portfolio. Safety means that no schedule of such trades has bounded cumulative downside and unbounded upside over all plausible date and world pairs.

Suppose each product of two claim payoffs can be replicated on $W_0$ by a gamble. For Boolean payoffs, conjunction suffices. [`products_iff`](../Rati/LogicalInduction/BooleanFrontier.lean) proves

$$
\text{some market is safe against every schedule}
\quad\Longleftrightarrow\quad
\text{some } W_n \text{ realizes only finitely many profiles}.
$$

Once the profile set becomes finite, it eventually stabilizes. For a nonempty final set, post the average of the distinct profiles at every date. If the stream becomes empty, zero prices suffice. No single world has to survive forever. This is an existence proof with access to the whole stream. It makes no assertion about online discovery of that final set.

## What makes the finite bound necessary?

At a one-day price $p$, depth $K$ means every portfolio losing at most one also gains at most $K$. [`centered_iff` and `peak_bound`](../Rati/LogicalInduction/BooleanFrontier.lean) show that each gamble $f$ nonnegative on all plausible profiles satisfies $f(v)\le (K+1)f(p)$. Consequently, if nonnegative gambles $f_i$ share a unit budget $\sum_i f_i(v)\le 1$ on **every** plausible profile, then

$$
\sum_i f_i(v_i)\le K+1
$$

for any choice of plausible winners $v_i$. [`depth_of_li`](../Rati/LogicalInduction/UniversalDepth.lean) gives one such bound for all sufficiently late dates of a safe market.

[`Packs`](../Rati/LogicalInduction/BooleanFrontierPortfolio.lean) requires a family attaining one at each point of **every finite sample** under this common budget. The general theorem [`exists_iff`](../Rati/LogicalInduction/BooleanFrontier.lean) uses this condition on each day. Thus $d$ distinct profiles require $K\ge d-1$, attained on a nonempty finite support by uniform prices (`optimal_depth`). Product replication implies `Packs` even for graded claims. Bounded polynomial separators distinguish pairs, then each new peak consumes part of the budget and older peaks are scaled by the remainder.

* [`Patterns.columns` and `Patterns.atom_market`](../Rati/LogicalInduction/BooleanFrontierSyntax.lean) give countably many Boolean atoms and worlds. Every finite sample of worlds admits every labelling by one atom. Yet each finite portfolio has a reflected world reversing its profit at prices $1/2$. Depth one suffices. Separate labels can overlap outside the sample. [`Patterns.no_extended_market`](../Rati/LogicalInduction/BooleanFrontierSyntax.lean) shows that closing these atoms under negation and conjunction makes safety impossible.
* In [Belnap–Dunn semantics](../Rati/LogicalInduction/BooleanFrontierFourValued.lean), every observation is a positive observation or its cash complement. `FourValued.unrestricted_iff_openAtoms` says safety is possible exactly when a common date forces both signs of all but finitely many atoms. With finitely many reports per day, safety is possible exactly for finite atom types.
* In [Łukasiewicz logic](../Rati/LogicalInduction/BooleanFrontierLukasiewicz.lean), negation and truncated subtraction amplify any difference of degrees to exact separation. `Truncated.packs` gives the common budget directly. `Lukasiewicz.unrestricted_iff` shows that a safe market exists exactly when some date leaves only finitely many plausible rational assignments.

## What survives without closure?

For a finite nonempty set of worlds, arbitrary claims and rational payoffs, [`Dual.strong`](../Rati/LogicalInduction/BooleanFrontierDual.lean) equates the best depth plus one with the **maximum** total payoff at assigned winners under the unit budget. Both optima are attained. This allows fractional peaks. [`Dual.dimension_bound` and `Dual.simplex_iff`](../Rati/LogicalInduction/BooleanFrontierDimension.lean) bound optimal depth by the affine dimension of the profiles, with equality exactly for a simplex hull. In affine dimension $r$, eliminating linear dependence reduces a packing to at most $r+1$ winners while preserving or increasing its payoff.

On a static set of worlds, [`Dual.finite_claims_iff`](../Rati/LogicalInduction/BooleanFrontierInfinite.lean) gives an exact test for finitely many rational claims. A safe market exists if and only if every portfolio bounded below is bounded above. Even with countably many claims, this test suffices in finite affine dimension. `Dual.rank_approx` gives the dimension bound with arbitrarily small positive slack.

Slack matters. With one claim paying $x/2$ at rational $x\ge 0$ satisfying $x^2<2$, `OpenCut.strict_depth_iff` proves that exactly the depths $K>1$ are achievable. Depth one would force $4p$ to be the supremum of the allowed indices, which does not exist in the rationals.

## How accurate must conjunction be?

Approximate each product of two Boolean claims by a gamble whose payoff differs from the product by at most $\varepsilon$ in **every** plausible world. Work over the rationals.

**No fixed positive tolerance forces finiteness.** But [`Approx.lower_bound`](../Rati/LogicalInduction/BooleanFrontierApproxThreshold.lean) proves that infinitely many distinct profiles at depth $K$ require

$$4\varepsilon(K+1)\ge 1.$$

Hence a fixed depth bound does give an accuracy threshold. On a shrinking stream, `Approx.vanishing_iff` recovers the finite-profile criterion if arbitrarily accurate replication is possible on arbitrarily late dates.

The proof uses binary mistake trees from online learning. Each node asks about a claim and every path must have a plausible witness.

* If a depth-$n$ tree exists, follow the cheaper branch at each step while trading a gamble covering the square of the sum of signed answers. Approximate products control its cross terms. The final gamble pays at least $n^2$ on one path and costs at most $n+4\varepsilon n^2$.
* If no depth-$n$ tree exists, predict each claim so a mistake lowers the remaining tree height. At any finite stage, two distinct claims have identical predictions for every current history. A disagreement forces a mistake. Repeat for $m$ pairs. Every world witnesses at most $n$ disagreements. Shifted approximations of exclusive-or each pay at least one somewhere and share the budget $n+4\varepsilon m$.

[`Approx.counterexample`](../Rati/LogicalInduction/BooleanFrontierApprox.lean) matches the reciprocal rate up to a constant. For $d=\lceil 1/(2\varepsilon)\rceil$, a countable language with infinitely many profiles admits safe constant quotes of depth $63d/2$. The language can depend on the tolerance. Each pair $x,y$, even among later claims, gets [a block](../Rati/LogicalInduction/BooleanFrontierApproxWorld.lean) with $4d$ ones, $4d$ zeros and $d$ copies of the equality bit $[x=y]$ in rotated positions. One slot per block can be overwritten. If $S$ is the block sum, $(x+y+S/d-5)/2$ approximates $xy$ with error at most $1/(2d)$.

[Coupled finite averages](../Rati/LogicalInduction/BooleanFrontierApproxMean.lean) explain why the overrides suffice. Set prices by averaging over independent uniform rotations with no overrides. Against a given portfolio, choose one slot per block uniformly and set it against the position there. Only one of nine rotations copies a changed input. The expected effect of earlier changes stays small enough that every holding moves against the trader by at least $2/(63d)$ per share in expectation. A unit loss budget therefore limits the total absolute shares to $63d/2$.

**Open question.** What is the optimal leading constant in the least depth achievable on infinite profile sets as $\varepsilon$ tends to zero? The bounds above put it between $1/4$ and $63/4$.
