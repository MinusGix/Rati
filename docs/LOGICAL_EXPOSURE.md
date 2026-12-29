# When can a menu of claims support a logical inductor?

In [B2](LOGICAL_INDUCTION_FRONTIERS.md#b2-delay-and-open-positions) each listed binary claim is eventually certified true and one share in total may be traded daily. **A protected market exists exactly when a single bound covers the number of dates with a false listing, for every horizon and every world still plausible then.** Repeated listings count repeatedly. This is [`Menu.unit_true_iff`](../Rati/LogicalInduction/Exposure.lean). Related results cover variable volume, graded payoffs and either binary answer.

## Setting

Use the [stream criterion](../Rati/LogicalInduction/Market.lean) over an Archimedean ordered field, including the rationals. The world sets $W_n$ shrink. The upside witness may change from date to date. A trader exploits a price path if its cumulative profit is bounded below over all pairs $(n,w)$ with $w\in W_n$ and unbounded above on those pairs.

Each day's order belongs to a prescribed set of finitely supported portfolios containing zero and closed under reversal and scaling by $[0,1]$. **Every schedule** of such orders is tested. The schedule witnessing exploitation may depend on the whole price path. This result supplies no uniform online seller. There is no convexity, enumeration or surviving-world assumption.

## The one-sided test

Day $i$ lists claims $S_i$ with total absolute share cap $c_i\ge0$. Trading the full cap on any one listed claim must be permitted. Mixtures within the cap are optional. Suppose each listed claim's payoff $v_w(x)$ lies on one side of its reference quote $A_i(x)$ across $W_i$. The side may depend on $i,x$. For each listing and each positive tolerance, some later world set must put every remaining payoff within that tolerance of the reference quote.

Pick at most one claim $x_i$ per day, charging zero for a skip. Define

$$
E_P(N,w)=\sum_{i=0}^N c_i\,|v_w(x_i)-P_i(x_i)|,\qquad w\in W_N.
$$

* [`Fits.selection_iff` and `exists_selection_iff`](../Rati/LogicalInduction/ExposureSelections.lean) say $P$ is protected exactly when **each selection** has a bound on $E_P$ over every horizon and plausible world. Existence is the same test at $A$.
* If each day's weighted errors are bounded across its listings and live worlds, [`Fits.protects_iff`](../Rati/LogicalInduction/Exposure.lean) gives **one bound for every selection**. If the daily boundedness holds at both $P$ and $A$, `Fits.price_iff` separates the test into bounded $E_A$ and bounded cumulative $c_i|P_i(x_i)-A_i(x_i)|$.
* [`Fits.binary_iff`](../Rati/LogicalInduction/Exposure.lean) allows either final binary answer. Sum $c_i$ once for each date on which some listing disagrees with that answer in $w$. At unit volume with eventual truth, this counts exactly B2's $K(N,w)$. Quoting one immediately is a witness whenever the count is bounded.

The [examples](../examples/Exposure.lean) give three controls. On the same stream proving earlier bits true, listing today's bit requires bounded daily volume, while listing all future bits requires bounded total volume. On another stream, $k+1$ claims remain individually open at date $2k$ but each world falsifies at most one. A final example shows why the distinction between bounds matters. With only day-zero volume and quotes $P_0(x)=x$ for zero-payoff claims indexed by natural numbers, each selection has a finite bound and no common bound works.

## Why the reference quote suffices

[`Universal.tail_bound`](../Rati/LogicalInduction/UniversalDepth.lean) gives a uniform late bound on upside for schedules risking one unit. Assume each allowed order's net payoff at $A$ eventually becomes uniformly small on remaining worlds. [`Exposure.protects_iff`](../Rati/LogicalInduction/ExposureTransfer.lean) then characterizes protection at $P$ by protection at $A$ plus one condition. On late finite windows where every cumulative profit at $A$ has absolute value at most one, the cumulative price discrepancy must tend uniformly to zero.

The [necessity proof](../Rati/LogicalInduction/ExposureSettlement.lean) stops at the first excessive discrepancy, reverses the schedule if needed, waits for settlement and repeats. The gain eventually contradicts the late bound. In reverse, a first-crossing estimate transfers a bound $C\ge1$ to $2C+1$ when discrepancies on unit windows are at most $1/(4(C+1))$. For [one-sided listings](../Rati/LogicalInduction/ExposureMenu.lean), choosing each trade's sign realizes $E_A$ simultaneously in every live world with no downside. Finite daily supports handle the initial segment.

## Two-sided errors can cancel

Suppose only multiples of one portfolio per day are tradable, with a fixed positive interval of coefficients around zero available every day. Normalize its net payoff $z_i$ at $A$ to lie in $[-1,1]$ and attain both endpoints on $W_i$. Assume settlement as above and $z_i=a_i z_{i+1}$ on $W_{i+1}$. Write $p_i$ for its price at $P$ minus its price at $A$.

[`Carry.Chain.price_iff`](../Rati/LogicalInduction/ExposureVariation.lean) requires exactly $p_i\to0$ and bounded partial sums of $|p_i-a_i p_{i+1}|$. For bounded premiums the sum condition alone suffices. The [accounting identity](../Rati/LogicalInduction/ExposureCarry.lean) charges these increments against the carried position, plus the final position times $p_N$. Small signed positions can realize all absolute increments simultaneously.

In [finite blocks](../Rati/LogicalInduction/ExposureBlocks.lean), claims in the same block move together until they settle at $1/2$. Carry is one within a block and zero at the close. The criterion charges price changes within blocks and the final premium of each block. In the [dyadic example](../examples/ExposureBlocks.lean), block $k>0$ lasts $2^k$ days. A constant normalized premium $2^{-k}$ per block is safe with unlimited leverage in today's claim, despite divergent absolute errors. Alternating its sign on successive dates permits exploitation at one share daily. Both quote paths lie in $[0,1]$, have identical absolute errors relative to settlement and converge to the same reference.
