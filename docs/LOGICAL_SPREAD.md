# Two prices sharing a permanent risk

Every day a new claim becomes available. Tomorrow we will know that it pays exactly what a reference claim pays. **We will never learn whether the reference pays.** Can we reveal today's exact price to a critic?

Yes, for either claim. Revealing both to different critics can make protection impossible. They need only the reduced denominators of the two prices. When they ask a finite number of questions the result changes again. [Pooling two bits](LOGICAL_POOLING_BITS.md) can be decisive. [Trading ahead](LOGICAL_ADVANCE.md) can give the same power to two separate readers. Varying the [reach of each reader](LOGICAL_PERSONAL.md) can make every reader in an infinite family essential.

The [worked example](../examples/LogicalSpread.lean) checks the comparisons in Lean. Run `lake build examples.LogicalSpread`.

## The experiment

Start with a stream $W_n$ of possible worlds with rational unit payoffs and a sequence of claims $q_n$. Assume the following.

* A world $v$ that pays one on **all** claims survives forever.
* Each $q_n$ can pay zero at $n$.
* One share per date has uniformly bounded loss from face value. For some $L>0$ and every $w\in W_n$, $\sum_{i\le n}(1-w(q_i))\le L$.

[Next-day proof](../Rati/LogicalInduction/EffectiveSpreadBound.lean) gives $L=1$. The condition also allows one failure that can persist forever.

[Enlarge the market](../Rati/LogicalInduction/EffectiveSpread.lean) by adding one world where everything pays zero. In an original world the new reference pays one and every copy pays what its original paid. Write $b_n$ for the reference price, $p_n$ for the price of the copy of $q_n$, and $d_n=b_n-p_n$. Both prices are for claims with possible payoffs zero and one at every date. Both answers can remain unknown forever. A position long one copy and short one reference has profit

$$d_n-\big(w(\text{reference})-w(\text{copy})\big).$$

The shared risk cancels. The potentially disappearing part is the difference in payoffs.

Prices are rational. Protection means that **for every countable family** of the stated readers there exists **one** market of unit prices on which none has uniformly bounded downside and unbounded possible upside. Readers know all previous prices. Their current observations may select an entire list of orders. Inside the list, sizes can use the usual continuous expressions in **all** current quotes. A selection based on the exact answer is an additional privilege. Until the [listing experiment](LOGICAL_POOLING_BITS.md), trading future copies is allowed.

## One price and the spread

Choose one of the two prices to reveal each day on any fixed calendar. Also reveal $s_n(d_n)$ for arbitrary functions $s_n$.

[`Spread.protects_iff`](../Rati/LogicalInduction/EffectiveSpreadCriterion.lean) gives the following necessary and sufficient condition. There is a common $0<c\le1$ and nonnegative $a_n$ with bounded partial sums such that for each $n$ **one answer** occurs densely throughout $(a_n,c)$. Density means occurrence in every open rational subinterval. The requirement is vacuous if $a_n\ge c$. This is precisely the [next-day test](LOGICAL_SIGNAL_COST.md) on the difference. A constant spread signal always qualifies. Thus `one_leg` protects even a reader of the entire designated price.

For necessity, give the base trader virtual prices $1-(b-P(\text{copy}))$. [Hedging each order](../Rati/LogicalInduction/EffectiveSpreadHedge.lean) reproduces its profit in every original world. In the added world the profit equals the profit at $v$. The [failure of the window test](../Rati/LogicalInduction/EffectiveSpreadBound.lean) supplies one trader exploiting **all rational paths**, so virtual prices outside $[0,1]$ pose no problem.

This also answers a question about [uniformly small tails](LOGICAL_SIGNAL_COST.md#which-assumptions-do-the-work). For the observed leg alone even the constant sequence $a_n=1$ has finite cost. In the all-zero world the total number of shares in a feasible nonnegative position is at most one. But any single late unit purchase is feasible. The exact answer cannot occur densely on a nonempty interval, so its left endpoints would have to exceed or equal $c$ every day. No such cost has uniformly small tails. [`no_tails`](../examples/LogicalSpread.lean) proves protection without that sufficient condition. The general classification for permanent losses remains open.

## Why fixing a price is safe

Take a protected base market $X$. Write $D_n(j)=1-X_n(j)$ and set

$$b_n=\tfrac12+e_n,\qquad Y_n(j)=b_n-\tfrac18D_n(j).$$

Use $e_n=0$ to fix the reference at one half, or $e_n=D_n(q_n)/8$ to fix the observed copy there. The base price signal is $s_n(D_n(q_n)/8)$, which still satisfies the window test. Register a buyer of one share of $q_n$ each day. Its loss is bounded by $L$ and in $v$ it collects every discount. Protection forces their partial sums to be bounded. Consequently $\sum e_n$ has bounded partial sums too.

That alone gives no bound on trading gains. Shares can be arbitrarily large. [The compiler](../Rati/LogicalInduction/EffectiveSpreadCompile.lean) reconstructs the published history and substitutes the price expressions into each order, omitting the reference and trading one eighth of each remaining order. If $g$ is a day profit in the published market, the compiled profit at $w$ is

$$\tfrac12g(0)+\tfrac38g(v)+\tfrac18g(w)+e_n\big(g(v)-g(0)\big).$$

For a solvent candidate add reserve $B\ge1$ and call the resulting cumulative capital $C_n$. Set $E_n=(C_n(0)+C_n(v))/2$ and $V_n(w)=C_n(0)/2+3C_n(v)/8+C_n(w)/8$. The [two permanent marks](../Rati/LogicalInduction/EffectiveSpreadCapital.lean) control the exposure to $e_n$, since $|g(v)-g(0)|\le2(E_{n-1}+E_n)$ with $E_{-1}=B$. Also $V_n\ge3E_n/4$ and $V_n\ge C_n(w)/8$.

Scale the compiled order on date $i$ by $f_i=1/\max(1,E_0,\ldots,E_{i-1})$. Let $U_n$ be its cumulative profit. [`account`](../Rati/LogicalInduction/EffectiveSpreadReserve.lean) proves

$$f_{n+1}V_n+\tfrac12\sum_{i\le n}(f_i-f_{i+1})E_i
\le U_n+B+2(1+B)\sum_{i\le n}e_i.$$

The left side is nonnegative. If the right side were bounded above, the sum of credits from stake reductions would have small tails. After $N$, a reduction can occur only at $E_i\ge1/f_N$. Halving $f_N$ would therefore spend at least half a unit of unweighted credit. This bounds $f_i$ away from zero and rules out unbounded peaks in $C_n$. [Register every rational reserve](../Rati/LogicalInduction/EffectiveSpreadCriterion.lean) before choosing prices. A successful trader would then give a successful [simulation](../Rati/LogicalInduction/EffectiveSpreadTransfer.lean).

## Two stationary observations

Suppose the answers are $f(b_n)$ and $g(p_n)$, using the **same functions on every date**. [`joint_iff_separate`](../Rati/LogicalInduction/EffectiveSpreadPair.lean) identifies three equivalent statements.

1. A common market can protect any countable family of readers seeing both answers together.
2. For any two policies, one reading each answer, some common market protects both.
3. At least one of $f,g$ has an answer dense in **some nonempty open subinterval** of $(0,1)$.

An answer does not have to occur near zero. [Blend toward a constant price](../Rati/LogicalInduction/EffectiveSpreadLocal.lean) to place the whole market inside the interval. Any constant in the unit interval respects portfolio bounds because of the two permanent worlds. Fix the opposite price and read the varying price as an affine function of the spread. Any fixed finite answer set on one side suffices, even alongside the other exact quote.

### How two readers coordinate

The converse uses two policies chosen **before** the market. Each has bounded downside on every unit market. At least one has unbounded peaks. A [joint reader can place both lists](../Rati/LogicalInduction/EffectiveSpreadPair.lean) and always win. The policies never exchange today's answers.

At stage $k$, set $t_k=2^{-(k+1)}/(k+1)$. Each trades $x$ copies against $x$ references, $-(k+1)\le x\le1$. The [matching rule](../Rati/LogicalInduction/EffectiveSpreadMatch.lean) asks for one of two outcomes.

* Both buy one and $d\ge t_k/2$. Stay at $k$.
* At least one sells $k+1$ and $d\le t_k$. Advance one stage. When $d<0$ neither reader buys.

Both readers reconstruct the stage from earlier quotes. Each stage change can cost at most $2^{-(k+1)}$ in cash. Total possible loss on purchases is at most $L$, so each reader risks at most $1+L$. [If stages stay bounded](../Rati/LogicalInduction/EffectiveSpreadStage.lean), purchases accumulate unlimited cash in the all-zero world. Otherwise the full seller at stage $k$ can mark at least $k-L$ in a world where the current copy fails and the reference pays.

When neither signal has a dense answer anywhere, [a finite set of answers leaves a gap](../Rati/LogicalInduction/EffectiveSpreadGrid.lean) in every open interval. Enumerate the answers that occur on rational inputs. For indices through $m$ on both sides, build continuous approximations to the two prices by putting each transition inside such a gap. The selected answers see only finitely many values. The approximated differences therefore miss a small open interval. Place the order transition there.

[Order these transitions](../Rati/LogicalInduction/EffectiveSpreadThreshold.lean) by $m$ inside $[t_k/2,t_k]$. Each reader uses its own index. The greater index covers both answers and forces an extreme order. If it gives a purchase, the lower transition has already finished too.

### Just the denominators

[An explicit rule](../Rati/LogicalInduction/EffectiveSpreadRamp.lean) uses the denominator $m$ of the reader's own reduced price. Ramp linearly from $-(k+1)$ to one over the interval of width

$$w=\frac{1}{2(m+1)^2\operatorname{den}(t_k)}$$

immediately below $t_k$. Otherwise keep the corresponding endpoint value. When $d<t_k$, the gap is at least the reciprocal of $\operatorname{den}(t_k)\operatorname{den}(b)\operatorname{den}(p)$. The larger denominator therefore gives a full sale. For $b=1$, $p=51/100$, $k=0$, the two sizes are $17/25$ and $-1$. At equality both buy.

[`Ramp.unbounded_prices`](../Rati/LogicalInduction/EffectiveSpreadDenominator.lean) even permits quotes outside the unit interval. If both denominators have known bounds, an ordinary policy can use the larger bound without reading either answer.

## Questions with a stopping requirement

For each leg give a family of Boolean questions and a set of allowed answer sequences containing every truthful sequence for unit prices. A joint reader must be able to decide its orders at every allowed pair using finitely many entries on each side.

[`Query.protects_iff`](../Rati/LogicalInduction/EffectiveSpreadQueryCriterion.lean) replaces the dense answer in statement 3 by **one allowed sequence whose every finite restriction occurs densely throughout the same interval**. This characterizes joint protection when each allowed set has the [countable subcover property](../Rati/LogicalInduction/EffectiveDialogueCover.lean), in particular for countable questions, truthful sequences or all sequences. Each side may have a different promise.

* For sufficiency [fix the other price](../Rati/LogicalInduction/EffectiveSpreadQuerySafe.lean) and meet the finitely many demands of the first $n+1$ readers on date $n$. [`pin_at`](../Rati/LogicalInduction/EffectiveSpreadConstraints.lean) can enforce a dense constraint chosen from the entire published history.
* For necessity choose [finite restrictions giving a gap in each mesh cell](../Rati/LogicalInduction/EffectiveSpreadQueryGrid.lean). The subcover allows a search that terminates on every promised tape. The [joint policy](../Rati/LogicalInduction/EffectiveSpreadQueryAttack.lean) chooses the appropriate pair of staircases. Rational threshold comparisons on each leg suffice even with termination required everywhere.

**One additional reply sequence changes the answer.** Ask whether the denominator equals $m$, for $m=0,1,\ldots$. On truthful replies, search until the first yes. [Two separate searches](../Rati/LogicalInduction/EffectiveSpreadQueryDenominator.lean) suffice to defeat all markets. If even one side must also handle the sequence of all negative replies, every countable family of joint readers can be protected. Every finite part of that impossible sequence is compatible with a dense set of prices. This equivalence holds for any promises containing the truthful replies.

There is a [whole-market version](../Rati/LogicalInduction/EffectiveDenseDenominator.lean) on **any** stream with unit payoffs. Ask about the denominators of any claims. If termination is required on the truthful rows and on the all-negative row, a common market can protect a countable family and keep every denominator strictly **above** an arbitrary bound chosen from the date, published past and name of the claim. [The general condition](../Rati/LogicalInduction/EffectiveDensePolicy.lean) is a single tuple of order lists for the first $n+1$ readers, realizable arbitrarily close to every candidate price row with a uniform tolerance across claims.

## Restrictions on the display

Now restrict the market itself. Suppose two menus of permitted quotes are prescribed each day. Each contains one half and is either finite or allows all unit prices. The readers are ordinary adaptive policies with no extra observations.

[`Display.permits_iff`](../Rati/LogicalInduction/EffectiveSpreadMenus.lean) gives protection exactly when the two finite restrictions overlap on only finitely many dates. Fix both prices during a finite opening, then [fix the restricted price](../Rati/LogicalInduction/EffectiveSpreadDisplay.lean) on each remaining date. In the other direction, take the maximum denominator of the finite choices whenever both menus are finite. Use the ramp on [just those dates](../Rati/LogicalInduction/EffectiveSpreadClock.lean). This attack works even without the assumption about one half or the menus on intervening dates.

The existence proofs allow classical choices of markets, partitions and calendars. They impose no polynomial runtime bound. See [computable traders](LOGICAL_TRADERS.md) for the separate question of finding trades algorithmically.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Overlapping evidence](LOGICAL_SIGNAL_COST.md) · [Pooling two bits](LOGICAL_POOLING_BITS.md)
