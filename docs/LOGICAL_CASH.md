# How much initial capital can a market defend?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [The announcement game](LOGICAL_ANNOUNCEMENTS.md) · [Shrinking menus](LOGICAL_COVERAGE.md) · [Lean examples](../examples/LogicalCash.lean)

A trader starts with rational cash $c$, submits an expression for how many shares to buy at today's price, and must stay solvent at every rational price. The market picks a permitted row. The trader wins as soon as its capital exceeds **one** in some live world. How hard is it to prevent a win?

Three questions lead to different tests. Keep the shrinking live sets $W_i$, the payoff vectors $v_w$ and the permitted price sets $D_i$ fixed.

| Stakes to defend from day $n$ | Condition on each day $i\ge n$ | Assumptions |
| --- | --- | --- |
| Every $0<c<1$ | [Approximate clearing for orders risking at most one](#a-one-day-test-without-payoff-bounds) | None |
| Every $0<c<1$ | [Every finite mixture of live profiles can be approximated](#why-mixtures) and the menu is nonempty | Each claim has its own payoff bound on $W_n$ |
| Exactly $1$ | [Simultaneous exact prices for portfolios with a floor](#what-changes-at-one) | None |

These tests concern a **specified starting date**. The [joint protection problem](LOGICAL_ANNOUNCEMENTS.md#the-test) needs only some positive stake from some date, along with nonempty menus and local upside on every date. For intermediate stakes the [portfolio support theorem](LOGICAL_COVERAGE.md) covers shrinking convex price sets.

For an exact threshold below one see [the closed interval](LOGICAL_INTERVAL.md). For what unbounded quotes can reveal about another claim see [pricing known laws](LOGICAL_LAWS.md).

## A one-day test without payoff bounds

For a one-day expression order $L$ write $g(p,w)=(v_w-p)\cdot L(p)$. Require

$$
\left[\forall p\in D_i,\ \forall w\in W_i,\quad g(p,w)\ge-1\right]
\ \Longrightarrow\
\left[\forall\epsilon>0,\ \exists p\in D_i,\ \forall w\in W_i,\quad g(p,w)\le\epsilon\right].
$$

[This is exact](../Rati/LogicalInduction/CompactAnnouncementMixtureSolvency.lean). While all marks are at most $x<1$, any solvent trade loses at most one. Request error $(1-x)/2$. The new marks are bounded by $(1+x)/2<1$, so the market can answer again. In the other direction, if some globally funded order beats $\epsilon$ on every permitted row, scale it by $1/(1+\epsilon)$, which is also the starting stake. The trader wins that day. It can wait in cash for a later violation.

The premise above only checks allowed prices. To see why this works, first impose the loss bound at **every** price. Passing the resulting test forces local upside by buying any portfolio with a floor in a quantity inversely related to its price above the floor. The [safeguard theorem](../Rati/LogicalInduction/CompactAnnouncementGuard.lean) can then protect an order funded only on the menu. Give it one extra unit of downside, halve the result and request half the tolerance. On the chosen row the safeguard must preserve the original order, since the alternative exceeds the clearing target.

This also proves that defending all subunit stakes for just **one turn on every future date** suffices to defend them forever. It does not identify an arbitrary single stake with its one-turn test.

## Why mixtures?

Assume each claim has a bounded payoff. A mixture is a finite probability-weighted average $r=\sum_j\alpha_j v_{w_j}$ with live $w_j$ and rational nonnegative weights summing to one. Approximating it means that for every finite set of claims and positive rational tolerance there is one permitted row within that tolerance on all those claims. No common price across all panels is required.

**Sufficiency.** At a candidate mean price the weighted average profit is exactly zero. Applying the [rational Gale–Nikaido–Debreu theorem](../Rati/LogicalInduction/CompactAnnouncementMixture.lean) to the vector of profits on a finite sample produces weights for which even the largest profit is small. On the finite traded support, [order sizes are bounded on mixtures](../Rati/LogicalInduction/CompactAnnouncementMixtureBounds.lean). Hence [a sufficiently fine sample](../Rati/LogicalInduction/CompactAnnouncementMixtureSample.lean) gives a bound for all live profiles. Finally [approximate this mixture by a permitted row](../Rati/LogicalInduction/CompactAnnouncementMixtureDense.lean), controlling the cost of the order as well as its changing quantities. This even clears orders without a loss budget.

**Necessity.** On a finite set $F$ buy $r_j-p_j$ shares of each $j$. The gain at $r$ is the squared error $E(p)=\sum_{j\in F}(r_j-p_j)^2$. At some live world the gain is at least that large by averaging. At *every* world it is at least $-E(v_w)/4$ by completing the square. Pick $H>0$ bounding $E(v_w)/4$ on the live set. Scaling the order by $c/H$ gives the [quantitative test](../Rati/LogicalInduction/CompactAnnouncementMixtureError.lean)

$$
\text{no one-day win from } c>0
\quad\Longrightarrow\quad
\exists p\in D_i,\quad cE(p)\le (1-c)H.
$$

If every row misses the mixture by squared error greater than $d>0$, the trader can already win with $c=H/(H+d)$. This proves [the equivalence](../Rati/LogicalInduction/CompactAnnouncementMixtureCriterion.lean) without any bound on permitted prices.

## What changes at one?

A gain of **any** positive size suffices. For every finite list of portfolios each bounded below on the live worlds, require a single permitted row pricing each portfolio at its payoff in **every** live world. This includes the empty list. [Exact pricing is necessary and sufficient](../Rati/LogicalInduction/CompactAnnouncementUnitCriterion.lean) each day. A win at one can always be achieved by waiting in cash and winning on a single date.

* A portfolio bounded below with unbounded upside defeats any proposed price by a safely sized purchase.
* Suppose a bounded portfolio takes values $l<h$. At a quote $t$ for it, trade a small multiple of
  $$
  \max\left(-2,\ 2-\max\left(0,\frac{2(t-l)}{h-l}\right)^2\right).
  $$
  This [expression](../Rati/LogicalInduction/CompactAnnouncementUnitSign.lean) changes sign inside $(l,h)$ and has **no rational zero**. When positive it earns at $h$, when negative it earns at $l$. If the absolute payoff is bounded by $B$, [scaling by $1/(4B+1)$](../Rati/LogicalInduction/CompactAnnouncementUnitOpen.lean) protects the budget even at arbitrarily large positive or negative prices. The argument uses rational quotes essentially.
* When every such payoff is constant but joint exact pricing fails, the [squared mispricing order](../Rati/LogicalInduction/CompactAnnouncementUnitExact.lean) earns strictly positive profit.

For sufficiency, any legal order starting from marks at most one has a payoff floor. Project the finitely many traded coordinates onto portfolios with bounded payoffs. This fixes the actual order. Pricing those finitely many projected directions exactly gives zero trading profit throughout the live set.

If each claim has a floor, [this says](../Rati/LogicalInduction/CompactAnnouncementUnitProfiles.lean) that all live profiles agree and their common row can be matched **exactly** on each finite panel, assuming a nonempty live set. In particular, with payoffs and quotes in the full unit cube every stake below one is always defensible. Exactly one is defensible precisely when all the current profiles already agree. The [ticket example](LOGICAL_SUBLANGUAGES.md#does-the-order-of-play-matter) uses this difference to compare two trader classes.
