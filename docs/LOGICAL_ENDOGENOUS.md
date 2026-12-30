# Endogenous diagonal bits

**A checked market can generate its own consistent evidence.** Quote bit $i$ on day $i$ at $x_i=P_i(i)$. A threshold $p_i\in[0,1]\cap\mathbb Q$ can be any function of the strictly earlier public prices. On a prescribed finite date $r_i>i$, announce the answer

$$
b_i=\mathbf 1[x_i<p_i].
$$

Equality gives false. The release dates can be out of order and there is no bound on the delays or number of simultaneous open claims.

[`Diagonal.construct`](../Rati/LogicalInduction/Endogenous.lean) generates a rational price path for any proposer and any extra enumeration of adaptive policies. The market protects the whole augmented enumeration on the stream it actually generates. It satisfies $|x_i-p_i|\to0$. If $p_i$ always lies in $[\delta,1-\delta]$ for a fixed $\delta>0$, the partial sums of $|x_i-p_i|$ are uniformly bounded. This includes a fixed interior threshold, the case of the conditional [`paradox_resistance`](../Rati/LogicalInduction/Introspection.lean) theorem.

## Why the recursion is well-defined

Start with all infinite bit sequences. The [world set on date $n$](../Rati/LogicalInduction/EndogenousBits.lean) fixes exactly the coordinates $i$ with $r_i\le n$. Every assignment to the other coordinates remains possible. For a finite query set $S$, enumerate its subsets and retain those matching the published constraints. Their indicators are the exact joint projections. The completed answer sequence is the unique surviving world.

The general [`Feedback` construction](../Rati/LogicalInduction/EndogenousReplay.lean) uses rational payoffs in $[0,1]$ on the initial worlds, decidable claim equality, claim codes and exact finite projection tables. Each day's table must depend only on strictly earlier prices. On date $n$, run the ordinary [checked adaptive maker](../Rati/LogicalInduction/Adaptive.lean) against the history through $n-1$, padded by zeros. Store the selected trial and active claims. Recomputing the tables from the completed run agrees on **every query set and every date through $n$**. This includes the earlier projections tested for budget breaches. Damping, candidate checks, failed trial count and selected quotes all replay exactly.

Thus the price path solves $P=\operatorname{market}(W(P))$. [`Feedback.fixed_iff`](../Rati/LogicalInduction/EndogenousReplay.lean) proves uniqueness for this particular maker, enumeration and proposer. Different proposers can lead to different outcomes. Execution needs runnable policies, proposals and projections. The fallback search is total and has no runtime guarantee.

## How the trading argument works

The first registered account requests $p_i-x_i$ shares. For a nonnegative margin $\tau$, the other accounts replace this with the continuous order

$$
q_i=(p_i-x_i-\tau)_+-(x_i-p_i-\tau)_+.
$$

[`Diagonal.policy_eq` and `member`](../Rati/LogicalInduction/EndogenousPolicy.lean) prove the exact orders and membership. The positive margins are $1,1/2,1/3,\ldots$. All accounts decide whether to trade before seeing today's quote. If their earlier open positions have total absolute size at least one they skip this order. Otherwise they execute the expression above. Open size stays at most two.

In the surviving world, a filled order earns $|q_i|(|x_i-p_i|+d_i)$, where $d_i=1-p_i$ below the threshold and $d_i=p_i$ otherwise. Every settled order has nonnegative gain on all remaining worlds. A positive margin guarantees at least $\tau$ per share. Uniform interiority gives the first account at least $\delta$ per share.

The [finite-volume argument](../Rati/LogicalInduction/EndogenousOrders.lean) is essential when answers can take arbitrarily long. Protection forces bounded total filled volume whenever the per-share gain has a positive lower bound. Choose a finite prefix after which all remaining filled volume totals less than one. Once that prefix settles, the account can never skip again. Its requested volume therefore has bounded partial sums too. Arbitrarily small margins force tracking even at the endpoints.

## What a finite run certifies

With next-day release the first account can trade every day and risk at most one unit. [`checked_tomorrow`](../Rati/LogicalInduction/EndogenousBounds.lean) applies the [firm's account bound](../Rati/LogicalInduction/AdaptiveBounds.lean) to give

$$
\sum_{i=0}^N \big((x_i-p_i)^2+d_i|x_i-p_i|\big)<24.
$$

Fewer than $24/\varepsilon^2$ errors can have size at least $\varepsilon>0$. This gives no deadline for the final error. For arbitrary delays, `checked_delayed` gives a bound of 48 on the dates the first account was open to trade.

In the [executable example](../examples/Endogenous.lean) with threshold $1/2$, next-day releases and zero proposals, the checked prices are $0,0,1/2$. The answers are true, true, false. The joint table on the three bits shrinks from eight possibilities to four, two and one. A second example sets the next threshold on the opposite side of $1/2$ from the previous quote and releases bit $i$ at $2i+1$. The tracking errors have bounded absolute sum, while consecutive quotes eventually stay more than $1/12$ apart.

## Two boundaries

* Requiring $x=\mathbf1[x<p]$ immediately is impossible for $0<p\le1$. [`no_immediate`](../Rati/LogicalInduction/EndogenousDiagonal.lean) proves the obstruction. Here day $i$ still permits both outcomes while pricing bit $i$.
* A discontinuous account could buy a full share below the threshold and sell one otherwise, including ties. At uniformly interior thresholds [`hard_exploits`](../Rati/LogicalInduction/EndogenousDiagonal.lean) proves exploitation even with the same exposure gate and arbitrary finite delays. [`no_policy`](../Rati/LogicalInduction/Endogenous.lean) rules out representing this gated bet by any one adaptive expression policy on all bounded price paths. If it were representable, register it in the extra bank and apply the construction.
