# A price can inform a trade without being tradable

[Research summary](LOGICAL_THEORY.md) · [Portfolio chains](LOGICAL_CHAINS.md) · [Capital](LOGICAL_CASH.md) · [Lean examples](../examples/LogicalLaws.lean)

Consider two claims. One always pays zero. The other pays $w$ in world $w$, with every rational world live forever. Their quotes are $x,y$. Any nonzero holding of the second claim gives losses with no lower bound in one direction. Nevertheless, seeing $y$ can make a decisive difference to a trader.

## Identical solvent portfolios, different protection

Compare two stationary menus

$$
A=\{0<x\le1,\ y\ge1\},\qquad B=\{p\in A:xy\ge1\}.
$$

[Both are convex](../Rati/LogicalInduction/CompactQuoteSignal.lean) under finite rational mixtures. The two projections onto each price coordinate are identical. For every row of $A$ there is one row in $B$ pricing **all solvent books** identically. Choose the same $x$ and set $y=1/x$. Those books hold only cash and the first claim.

* On $A$ a single price history can be chosen to protect each specified countable family of adaptive expression policies. The market can keep $y=1$ while making $x$ as small as necessary.
* On $B$ [one trader](../Rati/LogicalInduction/CompactQuoteSignalSeparation.lean) shorts $xy^2$ shares of the first claim. Its profit is $(xy)^2$, nonnegative everywhere and at least one at every allowed quote. No memory or knowledge of the final world is needed.

[Even the screened portfolio test](../Rati/LogicalInduction/CompactQuoteSignalChains.lean) passes on $B$. The price of the second claim cannot be bounded by screening solvent portfolios. This is why that hypothesis appears in the [moving-menu theorem](LOGICAL_CHAINS.md#moving-convex-menus).

## Exactly how small must the error be?

On **any** stationary subset $E\subseteq A$ the following is [necessary and sufficient](../Rati/LogicalInduction/CompactQuoteSignalRate.lean) for joint protection against adaptive expression traders.

$$
\forall k\in\mathbb N,\ \forall\epsilon\in\mathbb Q_{>0},\
\exists (x,y)\in E,\qquad xy^k\le\epsilon.
$$

For each fixed power, the first quote must be capable of approaching zero quickly enough to defeat amplification by the second. The [menu of rows](../Rati/LogicalInduction/CompactQuoteSignalEscape.lean) $(N^{-N},N)$ for integers $N\ge1$ passes. No finite row in its numerical closure has $x=0$. Requiring a single limiting quote pricing the known claim exactly would exclude this safe example.

## The general test

A portfolio is **known** if it pays the same amount on all worlds currently live. Call a date **rigid** if every portfolio with a payoff floor is known. Individual claims may have unbounded payoffs in both directions. Write $v_w(q)$ and $p(q)$ for the payoff and price of a portfolio $q$.

At a date with menu $D$, take any finite set $T$ of known portfolios, any finite panel $F$ of observed claims, and any natural $k$. Require one $p\in D$ satisfying

$$
\left(2+\sum_{j\in F}|p_j|\right)^k
   |v_w(q)-p(q)|\le1 \qquad(q\in T,\ w\text{ live}).
$$

[This condition](../Rati/LogicalInduction/CompactAnnouncementLawGrowth.lean) is equivalent to pricing the finite list to arbitrary accuracy after multiplication by any one expression in the allowed grammar. Every such expression has a polynomial bound, since its reciprocal operation is $1/\max(1,x)$. Conversely the displayed powers are expressible. The same row has to work for the whole list.

* **Necessity** holds eventually under individual protection even without rigidity. If amplification $X(p)$ leaves a known pricing error above a fixed tolerance at every row, buy each known portfolio with quantity proportional to $X(p)^2(v_w(q)-p(q))$. The [sum of squared errors](../Rati/LogicalInduction/CompactAnnouncementLawPrices.lean) is a sure gain.
* **Sufficiency** holds on a [rigid tail](../Rati/LogicalInduction/CompactAnnouncementLawClearing.lean). One projects the finitely many traded coordinates onto bounded payoff directions. Those directions are known. Controlling the pricing errors with the order sizes as multipliers suffices to make any solvent trade's gain arbitrarily small.

If all dates from $n$ are rigid, a cash stake strictly between zero and one is defensible from $n$ exactly when the displayed test passes on every date from $n$. For joint protection also check nonempty menus and local finite upside on all dates, and require the test only eventually. The [exact unit stake](LOGICAL_CASH.md#what-changes-at-one) is a separate question.
