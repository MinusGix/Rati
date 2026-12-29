# Can a predetermined trading schedule detect a problem?

[Research summary](LOGICAL_THEORY.md) · [Announcement game](LOGICAL_ANNOUNCEMENTS.md) · [Price signals](LOGICAL_LAWS.md) · [Portfolio trees](LOGICAL_PORTFOLIO_TREES.md) · [Lean examples](../examples/LogicalChains.lean)

There are three different tests. In each one the market chooses a whole history of permitted rational prices **after** it is given the trader or list.

| Test | Challenger |
| --- | --- |
| `Chain.OpenLoop` | Any one predetermined sequence of finite portfolios, with no peeking at prices. |
| `Panel.Individual` | Any one fixed list of arithmetic expressions for orders, with losses bounded by one on all histories. |
| `Panel.Joint` | Any specified countable list of adaptive policies. Each can choose today's expression after seeing the past. |

Protection means that a trader with bounded losses on the chosen history has bounded gains there. A different challenger can get a different answer. [Universal protection of one path](LOGICAL_UNIVERSAL.md) makes a stronger demand.

## The chain test

Let $W_i$ be decreasing sets of live worlds, $D_i$ the permitted rows of prices and $v_w$ the payoff row at $w$. A book $a$ includes cash and finitely many rational share quantities. Write $a(p)$ for its price, $a(w)$ for its payoff. A book is solvent today if $a(w)\ge0$ on $W_i$.

Start on day $n$ with cash $c>0$. A [chain](../Rati/LogicalInduction/CompactAnnouncementChain.lean) buys one solvent book $b$ per day. Each purchase must satisfy

$$
b(p)\le a(p)\quad\text{for every }p\in D_i,
$$

where $a$ is the incoming book. Carry $b$ to the next day. The chain succeeds if the last book pays strictly above one in some world still live that day. The date, world, and all holdings are chosen in advance. The trader can keep any savings as cash.

**The [open-loop theorem](../Rati/LogicalInduction/CompactAnnouncementChainOpen.lean) holds on arbitrary rational menus.** Every fixed schedule can be answered separately exactly when

1. each menu is nonempty,
2. on each date any portfolio with a payoff floor has a payoff ceiling,
3. there is a date $n$ and a single positive stake $c$ from which no finite chain succeeds.

No uniform bound on prices or payoffs is needed. Neither convergence nor persistence of a particular world is assumed.

### Both directions

If every starting date and stake admits a chain, [delay and rescale the chains](../Rati/LogicalInduction/CompactAnnouncementChainPool.lean). Budget a geometrically decreasing amount per chain and raise its target with its index. The total risk is at most one. Each date activates only finitely many chains. For each target, one date and one world work across **all** permitted histories. The expression implementation can also [protect its budget outside the menus](../Rati/LogicalInduction/CompactAnnouncementChainFunding.lean).

For the converse, fix a schedule. At each date [charge nearly its worst cost](../Rati/LogicalInduction/CompactAnnouncementChainAdverse.lean). A maximum need not exist. Choose a row no cheaper than a reference row that either lies within $2^{-(i+1)}$ of every alternative cost or forces a loss of at least $i$ at one live world. A bound on losses rules out the latter alternative on a tail. Earlier holdings have bounded upside on later live worlds by the local condition. Subtract those holdings, replace their possible contribution by cash and pay the remaining pricing discrepancies from a geometric reserve. Scaling to any prescribed stake and taking a sufficiently late high profit would now produce a successful chain.

### Which prices do fixed schedules see?

Adding all rational rows satisfying every rational affine inequality valid on $D_i$ preserves every purchase comparison. Write $C_i$ for this enlargement. It is closed under rational mixtures. [Convexification](../Rati/LogicalInduction/CompactAnnouncementChainPolar.lean) gives

$$
\mathrm{OpenLoop}(D)\ \Longleftrightarrow\ \mathrm{OpenLoop}(C).
$$

If each price coordinate has a bound on each sufficiently late date, the right side is also equivalent to $\mathrm{Joint}(C)$. Bounds may vary by coordinate and date. In particular, on bounded menus whose finite rational mixtures can be approximated on every finite panel, **all three tests on the original menus coincide** by [`convex_criterion`](../Rati/LogicalInduction/CompactAnnouncementChainCriterion.lean).

## Moving convex menus

Prices can be unbounded if the chain has a further way to justify a purchase. On date $i$ the trader may present any finite list $T$ of solvent books. Require the comparison only on

$$
E_i=\{p\in D_i:\ a'(p)\ge -1\text{ for all }a'\in T\}.
$$

A different list can be chosen for each date. This is the **screened chain test**. The assertion that no chain succeeds at $n,c$ must now hold for every choice of those lists.

Why is the comparison valid elsewhere? Put $u_{a'}(p)=\max(0,-a'(p))$. Buying $u_{a'}(p)$ copies of each book yields trading gain at least $\sum_{a'\in T}u_{a'}(p)^2$ in every live world. This exceeds one on an excluded row. Scale the basket by the positive part of the deficit $b(p)-a(p)$. It [covers the entire shortfall](../Rati/LogicalInduction/CompactAnnouncementChainScreen.lean) and buys nothing where the exchange is already affordable.

The [moving-menu theorem](../Rati/LogicalInduction/CompactAnnouncementChainMoving.lean) assumes on a tail that

* finite rational mixtures of allowed rows can be approximated by allowed rows on any finite set of coordinates,
* on each finite set of coordinates some screen makes all remaining quotes there bounded.

For the second assumption it suffices that **each coordinate has either bounded payoffs or bounded prices** on the given date. For payoffs bounded by $K$, test the books holding $K$ cash and one positive or negative share. They force $|p_j|\le K+1$. The two assumptions permit menus to move in either direction.

With these assumptions, `Individual` and `Joint` are each equivalent to conditions 1–3 with screening allowed. For a starting date on that tail with nonempty future menus, no screened chain at $c$ is equivalent to an indefinite defense at **every** $0<d<c$. [The endpoint](LOGICAL_INTERVAL.md) can behave differently.

The reason a single chain can replace an adaptive attack is [local](../Rati/LogicalInduction/CompactAnnouncementChainLocal.lean). For the finite coordinates of a bid $L$, choose a screen and find a permitted quote $p$ with

$$
r(L(p))-p(L(p))\le\epsilon\qquad(r\in E_i).
$$

Here $r(q)$ is the cost of share order $q$. The inequality follows by applying the mixture clearing theorem to the bounded projection of the comparison rows. The actual quote $p$ can lie outside the screen. Carry the position the adaptive trader would reach at that quote, with a small reserve. Repeat with half the reserve. This selects one branch at each step. The [diagonal argument](../Rati/LogicalInduction/CompactAnnouncementChainDiagonal.lean) combines different screens for different stakes using only finitely many tests per date.

## Two limits of the reduction

* **Screens can matter even with zero payoffs.** On a [stationary convex menu](../Rati/LogicalInduction/CompactQuoteSlope.lean) let $x+\sqrt 2\,y>1$. Lean describes this by a rational interval around the cut where $x+ty\ge1$. Any fixed rational order can be priced at zero somewhere on the menu. The expression order $(-4x,-4y)$ instead earns $4(x^2+y^2)\ge4/3$ at every allowed row, with no downside anywhere. [The unscreened test passes and the screened one fails](../Rati/LogicalInduction/CompactQuoteSlopeGame.lean).
* **A necessary bound.** If a coordinate can have both unbounded prices and unbounded payoffs, [a signal](LOGICAL_LAWS.md) can distinguish two menus even when no solvent portfolio or screen can. [Replacing rows that agree](../Rati/LogicalInduction/CompactAnnouncementChainSolvent.lean) on all solvent books preserves both chain tests.
