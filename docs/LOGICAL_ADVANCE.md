# When does trading ahead make two private bits as powerful as a joint report?

**Count how many past observation dates can still affect an unsettled copy.** For full private prices, a uniform bound on that count is necessary and sufficient. For one private binary digit each, count just the dates when both questions went sufficiently deep.

Consider two rules that both allow a trade in copy $2n$ on day $n$ whenever $n$ is a power of two. One offers this privilege only then. The other offers it every day. Both let trades reach arbitrarily far ahead. On day 16 the first rule has one earlier date that still matters, day 8. The second has eight, days 8 through 15. Only the first rule protects arbitrary countable families of separate readers. Give one reader just the first digit between powers of two and the second rule becomes safe too. A reader allowed to pool both answers can still defeat every market. [Lean checks all three comparisons.](../examples/LogicalAdvance.lean)

## The model

Use the [shared risk and fresh copies](LOGICAL_POOLING_BITS.md). The permanent claim $B$ pays either zero or one. All copies fail if $B$ fails. If $B$ pays one, any subset of copies $j\ge n$ can still fail on day $n$, while all $j<n$ pay one. All prices are rational in $[0,1]$. A trader exploits the market if its cumulative marks across all dates and worlds then plausible are bounded below and unbounded above.

A **calendar** $h(i)\ge i$ lists $B$ and every copy $j\le h(i)$ for trading on date $i$. The calendar need not be monotone. One group observes the price of $B$ and the other the price of the current copy $i$. Each reader knows the whole published past. Its observation selects an order list. Within that list, quantities can depend continuously on **all** current quotes, even outside the listing. A market protects a class if, given countably many readers on each side, there is one price path on which none exploits.

For prescribed private digit positions $a_i,b_i$ starting at zero, put

$$C_M(n)=\#\{i<n\mid n\le h(i),\ M\le a_i,\ M\le b_i\}.$$

| Each reader may select orders using | Protection is possible exactly when | Lean |
| --- | --- | --- |
| Its own exact price, with finitely many lists at each history | $C_0(n)$ is bounded | [`Relay.protects_iff`](../Rati/LogicalInduction/EffectiveRelayCriterion.lean) |
| Digit $i$ of its own price on date $i$ | $C_0(n)$ is bounded | [`Relay.pair_iff`](../Rati/LogicalInduction/EffectiveRelayCriterion.lean) and [`Mixed.protects_iff`](../Rati/LogicalInduction/EffectiveMixedCriterion.lean) |
| Its prescribed digit | For some $M$, $C_M(n)$ is bounded | [`Mixed.protects_iff`](../Rati/LogicalInduction/EffectiveMixedCriterion.lean) |
| Its prescribed digit, with no restriction on destinations | $\min(a_i,b_i)$ is bounded | [`Mixed.free_iff`](../Rati/LogicalInduction/EffectiveMixedFree.lean) |
| Both prescribed digits together, even with no advance trading | $\min(a_i,b_i)$ is bounded | [`Corner.pool_iff`](../Rati/LogicalInduction/EffectiveCornerSeparation.lean) |

Only a finite difference of at most $M$ separates $C_0$ and $C_M$ in the second row. A date counts only once, even if many trades are available then. A thousand dates can count even if they all list the very same last copy.

If the appropriate bound fails, **two fixed private readers** suffice. Each needs only $B$ and a single copy per day. Each has mark at least $-2$ everywhere. For every target there is a date by which some possible mark of some reader exceeds it, uniformly over all price paths. Which reader ultimately exploits can depend on the path. A high possible mark need never be realized after settlement.

## Why a long trade by itself is harmless

Consider the first row and assume $C_0(n)\le K$. Aggregate the readers on each side into a [budgeted firm](../Rati/LogicalInduction/EffectiveCornerFirm.lean). Each firm has floor $-3$. Let $D,T$ be its marks in the two permanent worlds, all zero and all one. The only other risks are subsets of unresolved copies failing when $B$ pays one.

On day $n$ give a resolved copy weight zero. For $j\ge n$ give it weight

$$w_{nj}=8^{-(K+1)\#\{i<n\mid j\le h(i)\}}.$$

Whenever a copy is offered for trade, its weight drops by a factor $8^{K+1}$ before the next day, or goes to zero if it settles. It can wait without being offered for a million days without losing any more weight. Its [minimum until settlement](../Rati/LogicalInduction/EffectiveCalendarRates.lean) is $8^{-K(K+1)}$.

Quote $B$ at $1/2+w_{nn}u/8$ and copy $j$ at that price minus $w_{nj}(u+v)/8$ for $0\le u,v\le1/4$. Each firm's private price depends on only one parameter. The [finite walk](LOGICAL_POOLING_BITS.md#why-separate-readers-can-be-protected) changes the other parameter when the firm is selling too much. It keeps the total of the two permanent means $(D+T)/2$ nonpositive and each firm's weighted closing holdings at least $-512$.

Why can the walk restart tomorrow? The [book calculation](../Rati/LogicalInduction/EffectiveCalendarBook.lean) bounds each earlier order's current weighted value below by $-536\cdot8^{-(K+1)}$. Any negative contribution must come from a date counted by $C_0$. The total opening position is at least $-66$. This closes the induction. Testing the positions against arbitrary subsets of failures then bounds the firm's mark by $9+524\cdot8^{K(K+1)}$. [The market](../Rati/LogicalInduction/EffectiveCalendar.lean) protects both groups. The constants are sufficient. The simpler bound for a [fixed horizon](LOGICAL_POOLING_BITS.md#allowing-earlier-trades) is often smaller.

## When precision comes and goes

Suppose $C_M(n)\le K$. Work on an auxiliary unit market and [scale its quotes](../Rati/LogicalInduction/EffectiveMixedBits.lean) by $2^{-(M+2)}$ towards the all-zero world. All shallow digits are now zero. The scaling is applied inside the order expressions too. Safety transfers because the all-zero world stays plausible.

Use the weights above with a shorter accounting calendar $g$. Put $g(i)=h(i)$ on dates with two deep questions, and $g(i)=i$ elsewhere. **The actual trades still reach $h(i)$ on both kinds of date.** This is why simply discarding the shallow dates would leave a gap.

* With two deep questions use the [two-parameter walk](../Rati/LogicalInduction/EffectiveMixedHard.lean). It keeps the sum $A$ of the two permanent means from increasing.
* Otherwise one menu is fixed. Hold the other private price at $1/2$, fixing its menu as well. Write $p$ for that pinned claim and $X$ for the total order. For a vector $z$ in the unit cube use candidate prices $V_j=1/2+(z_p-z_j)/4$. Apply the [continuous market maker](../Rati/LogicalInduction/EffectiveMixedSoft.lean) to the order $(\sum_j X_j)e_p-X$. This supplies **one** rational row satisfying, for every test vector $z$,

$$A_{i+1}-A_i\ \le\ 2^{-i-1}+
\frac{\langle z,X\rangle-z_p\sum_j X_j}{4}.$$

The zero test gives $A\le1$, so the permanent marks lie in $[-3,11]$. Now test each earlier shallow day with **today's weights**. Both private claims from that earlier day have settled, so the pinned term vanishes. The inequality pays for any outstanding sales using the change in $A$. Earlier deep dates use the weight drop as before. Summing telescopes and gives [opening bounds](../Rati/LogicalInduction/EffectiveMixedLedger.lean) of $-158$ for the two firms together and $-264$ for each separately. On the current shallow day the pinned term can be bounded by the change in $T-D$ across the firms.

Both rules give closing holdings of weighted value at least $-2048$. The resulting auxiliary bound per firm is $11+2062\cdot8^{K(K+1)}$. [`Mixed.market`](../Rati/LogicalInduction/EffectiveMixedMarket.lean) constructs a single path on which the two rules work together.

## How two private readers force a gain

Suppose $C_M$ is unbounded for every $M$. [Select blocks](../Rati/LogicalInduction/EffectiveRelayPlan.lean) of dates in advance. All last-listed copies from a block are still open at its last selected date. Every one of them has settled before the next block. Discarding a finite prefix can reduce the count by only a finite amount, so each block can be as long and both digits as deep as required. No reader sees the other's current answer.

At stage $k$ put $m=k+1$, $\lambda=1/(512m)$, $N=512m^2$, $f=2^{-k-2}$. There are at most $N$ trades in a block. A block that starts at stage $k$ uses increasing [thresholds](../Rati/LogicalInduction/EffectiveRelayThreshold.lean) $t$ with ratio $128m$ and final value $f/(4m)$. This makes all earlier costs in a block sum to at most $t/16$. Before publishing any prices we can plan block $r$ for all stages $k\le r$.

On date $i$ write $d$ for the price of $B$ minus that of the current copy, and $e$ for the corresponding difference using the last listed copy $h(i)$. Quantities below are in units of each reader's current capital scale. Every order in a copy is offset by the opposite quantity in $B$.

1. The reference reader trades $x$ units of the **last listed** copy. For bit zero it ramps from zero to one over $8mt\le e\le16mt$. For bit one it ramps from $-\lambda$ to zero over $32mt\le e\le64mt$.
2. The other reader trades $y$ units of the **current** copy. It has two continuous order expressions for its own bit, one for each hypothesis about the reference bit. The [digit construction](LOGICAL_POOLING_BITS.md#one-digit-from-each-side) guarantees that the correct hypothesis gives an extreme order, either $-m$ or $1$. Both expressions give $-m$ at $d\le t$ and $1$ at $d\ge2t$. Blend from the first expression to the second over $16mt\le e\le32mt$.
3. If $y$ is intermediate, $x$ must already be $1$ or $-\lambda$. Indeed when $x$ is intermediate or zero, the second reader is using the correct expression. The [single-step proof](../Rati/LogicalInduction/EffectiveRelayChoice.lean) also gives $xe\ge-t/8$ and $yd\ge-2mt$. A full purchase earns at least $8mt$ or $t$ respectively in either permanent world.

[Stop the block](../Rati/LogicalInduction/EffectiveRelayBlock.lean) at the first full current sale or full purchase. A full current sale advances the stage, even if there was a purchase as well. A purchase alone restarts the same stage in the next block. If neither occurs in $N$ trades, then $x=-\lambda$ on every trade. These $N$ sales are all open at once and total $m$ units, so advance in that case too. A single world in which $B$ pays and all open copies fail witnesses the gain on those shorts. Repeated destinations cause no problem.

### Why the two accounts stay solvent separately

Start each scale $s$ at one. After the block, multiply it by $1+q/2$ where $q$ is that account's normalized permanent cash gain. Its mark before the next block is exactly $2(s_{\rm new}-1)$. At every prefix the normalized cash loss is at most $f$. At most one purchase per account can still fail. The current purchases resolve the next day and all advance trades before the stopping trade are sales. This proves the [floor of $-2$](../Rati/LogicalInduction/EffectiveRelayRisk.lean) for each reader. All decisions to stop, change stage and resize can be [reconstructed from the past](../Rati/LogicalInduction/EffectiveRelayPolicy.lean).

On a restart one purchase earns enough to cover both costs with room to spare. If one net gain is at least $3x$ and the other is at least $-x$, with $0<x\le1/4$, then the product of scale multipliers is at least $1+x/2$. On an advance the product can decrease by a factor no worse than $1-f$. [The product invariant](../Rati/LogicalInduction/EffectiveRelayCapital.lean) is

$$s_Ls_R\ge1/2+2^{-k-1}.$$

Suppose all marks plus two were bounded by $U>0$. Each scale would be at most $U$, and an advance would exhibit a mark plus two of at least $ms$ on one side. Therefore $m\le2U^2$ on every advance. Staying at a fixed stage forever is also impossible since each restart multiplies the product by at least $1+t_{\rm first}/8$.

For a [uniform deadline](../Rati/LogicalInduction/EffectiveRelayDeadline.lean), take an integer $K>2U^2$. The potential $s_Ls_R+(U^2+1)k$ increases by at least the minimum of one and the first thresholds divided by sixteen for $k\le K$. Under the proposed bound it cannot exceed $U^2+(U^2+1)K$. Hence a fixed finite number of blocks suffices. [`Relay.Deep.attack`](../Rati/LogicalInduction/EffectiveRelayAttack.lean) gives the two policies and the deadline. This proof places no efficiency bound on their descriptions or trading dates.

## Removing all listing limits

Suppose $\min(a_i,b_i)$ is unbounded. Pick strictly increasing dates $t_j$ with both digits at least $j$. Use $h(i)=t_{2i+1}$. On date $t_{2m+1}$ the $m+1$ earlier dates $t_m,\ldots,t_{2m}$ all reach that far and have both digits at least $m$. This supplies unbounded overlap at every resolution. Conversely a bounded minimum permits protection even against joint readers. Thus without listing limits [separate and joint observation agree](../Rati/LogicalInduction/EffectiveMixedFree.lean) on existence.

The equivalences concern the class of readers on a **common** calendar. For any finite list of individually bounded calendars their pointwise maximum still has bounded overlap, by summing the bounds. For countably many readers the answer depends on how horizons vary. [Fixed personal horizons](LOGICAL_PERSONAL.md) always permit protection. Add just one reader who can trade arbitrarily far ahead and even a calendar with overlap one can allow an infinite family to defeat every market.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Pooling two bits](LOGICAL_POOLING_BITS.md) · [Two prices](LOGICAL_SPREAD.md) · [Lean example](../examples/LogicalAdvance.lean)
