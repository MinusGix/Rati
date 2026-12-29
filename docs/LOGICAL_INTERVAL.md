# When does winning take exactly two days?

[Research summary](LOGICAL_THEORY.md) · [Announcement game](LOGICAL_ANNOUNCEMENTS.md) · [Capital and clearing](LOGICAL_CASH.md) · [Lean examples](../examples/LogicalInterval.lean)

One claim has rational payoffs in $[0,1]$. At each date both zero and one are possible. Other worlds can disappear. The price can be any rational number in the same closed interval $[l,h]\subseteq[0,1]$ every day. A trader announces an expression giving the order at today's price. Its capital must stay nonnegative even at forbidden prices. It wins as soon as capital is **strictly above one** at some live world.

## The boundary

For cash $c>0$, write $m=\min(1-l,h)$. The [exact calculation](../Rati/LogicalInduction/CompactAnnouncementIntervalCriterion.lean) is

| What can the market defend? | Necessary and sufficient condition |
| --- | --- |
| A single turn | $c\le m$ and $c<1$ |
| Indefinitely | $c\le m$ and at least one of $l=h$, $c<1-l$, $c<h$ |
| One turn only | $l<h$ and $c=1-l=h<1$ |

Thus the stake ¾ needs exactly two dates on [¼, ¾]. Widening the menu to [⅕, ¾] gives the market an indefinite defense at ¾. Keeping only the single price ½ defends ½. When both comparisons are tight, a single permitted quote and a genuine interval behave differently.

More generally, let the incoming position have value $g(t)=b+qt$ at payoff $t$, with $g(0),g(1)>0$. Indefinite defense holds precisely when

$$
g(l)\le 1-l,\qquad g(h)\le h,
$$

and either the interval is a singleton or at least one inequality is strict. For all these starting positions **every eventual win has a two-turn strategy**. This is stronger than passing from eventual wins to finite wins with a little more initial capital.

## Why the endpoints matter

An order of size $u(p)$ at price $p$ changes the value at $t$ by $u(p)(t-p)$. If a solvent position has value above one at outcome zero, its price at $l$ exceeds $1-l$ when $l<1$. The analogous statement for outcome one uses $h>0$. In the other direction, if either price comparison fails and both outcome values are at most one, the slope lies in $[-1,1]$. This lets the trader buy the claim or its complement with money left over at every permitted quote. A [guarded rebalance](../Rati/LogicalInduction/CompactAnnouncementRebalance.lean) maintains solvency elsewhere.

When at least one comparison is strict, the market can [preserve this condition](../Rati/LogicalInduction/CompactAnnouncementIntervalDefense.lean). Choose $l$ if the proposed order there is nonpositive, or $h$ if the order there is nonnegative. Otherwise, on a sufficiently fine rational grid, the order changes sign between nearby points. The [crossing argument](../Rati/LogicalInduction/CompactAnnouncementIntervalCrossing.lean) gives a small order of the appropriate sign. It respects the tight comparison and consumes less than the remaining slack at the other endpoint. With no slack and cash below one, an arbitrarily small order still suffices to avoid losing **today**.

## Why the horizon changes at equality

Suppose $l<h$ and both comparisons bind. On the first date [trade a small positive multiple](../Rati/LogicalInduction/CompactAnnouncementIntervalTrade.lean) of

$$
u(p)=\max\left(-2,\ 2-\left(\max\left(0,\frac{2(p-l)}{h-l}\right)\right)^2\right).
$$

This expression cannot vanish at a rational price, since two has no rational square root. A positive order improves the position at $h$. A negative order improves it at $l$. The order is scaled using a strictly positive lower bound on the incoming capital. Enough remains to execute the winning rebalance on the second date. The trader can choose which rebalance to use after the first quote.

The rational price assumption is material. A real zero of the expression lies inside the interval. A different [open-menu example](LOGICAL_ANNOUNCEMENTS.md#why-the-extra-cash-matters) shows that without the stationary closed-interval assumptions, the winning date can depend on the price history without any common finite deadline.
