# Protection against adaptive expression policies

[Research tree](LOGICAL_INDUCTION_TREE.md) · [The price game](LOGICAL_PRICE_GAME.md) · [Observations](LOGICAL_PRICE_ACCESS.md) · [Lean examples](../examples/LogicalAnnouncements.lean)

**When does answering each critic separately let us answer an entire list?** For adaptive expression traders, the two requirements coincide for *every* sequence of permitted rational price sets. We can even restrict the separate tests to a trader making finitely many binary decisions per date.

A policy can consult the whole published history before each turn. It submits a finite expression for how to trade at today's candidate prices. The market then chooses the prices. The order of those two moves matters.

For tests using portfolios directly, see [fixed schedules and moving convex menus](LOGICAL_CHAINS.md) and [finite records of price history](LOGICAL_PORTFOLIO_TREES.md). Compare the [closed interval](LOGICAL_INTERVAL.md) with the open-menu example below.

## The test

Let $W_n$ be decreasing sets of live worlds, $v_w$ the payoffs of the claims in world $w$, and $D_n$ the set of permitted price vectors. Prices and payoffs are rational. Allowed rows can relate infinitely many claims. The claims and the worlds can be uncountable. There need be no common surviving world, rate of settlement, bound on prices or bound on individual payoffs.

A position $A$ is cash plus finitely many shares. Write $A(w)$ for its value at the payoffs in $w$ and $A(p)$ for its value at prices $p$. An [order rule](../Rati/LogicalInduction/CompactAnnouncementOrders.lean) $L$ is a finite sum of fixed portfolios with scalar multipliers. Multipliers are built from rational constants, individual prices, addition, multiplication, maximum and $x\mapsto1/\max(1,x)$. These are exactly the current responses of [adaptive policies](../Rati/LogicalInduction/CompactAnnouncementPolicies.lean) after a fixed history.

In the [announcement game](../Rati/LogicalInduction/CompactAnnouncement.lean) begin day $n$ with $A$.

1. The trader announces $L$. At **every** rational vector $p$, even outside $D_n$, buying $L(p)$ at $p$ must leave a position $B_p$ with
   $$
   B_p(w)=A(w)+v_w(L(p))-p(L(p))\ge0 \qquad(w\in W_n).
   $$
2. The market chooses $p\in D_n$. If $B_p(w)>1$ in **some** live world the trader wins. Otherwise carry $B_p$ into the next day.

Here $v_w(q)$ and $p(q)$ sum payoffs and costs over the shares in $q$. Cash pays for the trade exactly. A winning strategy must reach its target after finitely many moves on each permitted path. Initially the time can depend on the path.

**Joint protection holds precisely when all three tests pass.**

* Every $D_n$ is nonempty.
* On each date, every finite portfolio whose payoff has a lower bound on $W_n$ also has an upper bound there.
* There is **one** starting day $m$ and **one** rational cash stake $c>0$ from which the market can prevent the trader winning for **every finite horizon**. The market's choices may depend on the horizon.

The third test is equivalent to the existence of a positive stake admitting an indefinite defense. The stake can change. [Exactly one quarter](#why-the-extra-cash-matters) illustrates why.

For tests avoiding the infinite game, compare [finite and countable sublanguages](LOGICAL_SUBLANGUAGES.md), [the unit threshold](LOGICAL_CASH.md) and [support for one possible winner at a time](LOGICAL_COVERAGE.md). The last test characterizes protection by one-day comparisons on shrinking convex menus with bounded payoffs per claim.

## What this decides

The [game theorem](../Rati/LogicalInduction/CompactAnnouncementCriterion.lean), [binary reduction](../Rati/LogicalInduction/CompactAnnouncementBinary.lean) and [finite-horizon theorem](../Rati/LogicalInduction/CompactAnnouncementCompress.lean) give these equivalent statements.

| Demand | What the price chooser has to supply |
| --- | --- |
| Separate, small tests | For each funded [binary decision program](../Rati/LogicalInduction/CompactAnnouncementDecisions.lean), some permitted price history on which its gain is bounded. Each order uses a finite tree. Each branch tests the sign of one scalar expression on one **earlier** row. Each leaf is an expression order on today's row alone. |
| Separate, adaptive | A separate answer for every funded adaptive policy, including policies with unrestricted access to the past. |
| Joint | For any countable list of adaptive policies, one permitted history protecting the entire list. Each policy with bounded loss on this history must have bounded gain there. |
| Selection | For lists given by finite observations of a description, choose a protecting history whose rows also require only finite observations of that description. The space of descriptions is assumed nonempty. |
| Game | The three tests above. |

A funded trader has loss at most one at every live world and date on **all** price histories. Gain and loss refer to cumulative trading profit. The general policies in the joint assertion can have arbitrary downside. Which ones have bounded losses can depend on the history.

**Failure gives one funded binary program.** For every target $M$ there is a common deadline $N$ such that on every permitted path some live world witnesses profit above $M$ before $N$. If the local upside test holds, even the possible witness worlds can be chosen from [one finite list per target](../Rati/LogicalInduction/CompactAnnouncementUniform.lean). A one-day portfolio with unbounded upside is the separate case. No bound on program size or running time as a function of the date is asserted.

The joint assertion allows the history to depend on the list. The [slow-evidence example](LOGICAL_PRICE_GAME.md#when-must-prices-depend-on-the-traders) explains why fixing a single market before seeing any traders can fail.

## How a defense protects a whole list

Give a separate account to each pair consisting of a policy and a proposed integer loss bound. Fund the accounts at successively smaller scales. A new account must represent all the policy's outstanding positions. It enters at a scale that [pays for those holdings](../Rati/LogicalInduction/CompactAnnouncementAccounts.lean) within its allocation. Retire it permanently on a breach. A trader with bounded losses on the actual history has some account that stays active.

There is a difficulty with this argument. Retirement depends on today's price and can be discontinuous. The market defense only accepts expression orders. In particular, just deleting the breached accounts from a proposed bid would be unjustified.

The [safeguard lemma](../Rati/LogicalInduction/CompactAnnouncementGuard.lean) repairs the bid. Given a solvent initial book, a proposed expression order, any $\epsilon>0$ and target $K$, there is another expression order with these properties.

* It loses at most $\epsilon$ below zero at any quote.
* At any quote at which the proposal leaves the book solvent, the replacement either executes the proposal exactly or leaves a live mark above $K$.

First [project](../Rati/LogicalInduction/CompactAnnouncementProjection.lean) onto directions with bounded payoffs. This fixes every trade between solvent positions by the local upside test. On the resulting finite support a [finite sample](../Rati/LogicalInduction/CompactAnnouncementSampling.lean) controls all marks once their sample magnitudes are bounded. [Scale the order](../Rati/LogicalInduction/CompactAnnouncementScale.lean) to cap those samples, then taper it off when a sample becomes too negative. A cap reached by a solvent book already pays the target.

Pool these replacements, covering their errors out of a [cash reserve](../Rati/LogicalInduction/CompactAnnouncementCarry.lean). The defense must supply a quote at which no account has hit its scaled target. At that quote the new book dominates all the accounts that need to survive. Comparing **payoffs on live worlds** avoids assuming that an arbitrary permitted quote assigns nonnegative cost to every nonnegative payoff. This gives the [selector](../Rati/LogicalInduction/CompactAnnouncementSelect.lean). Its finite observations of the description are an existence guarantee. Access to a winning defense need not be computable.

## Why a finite certificate suffices

For a fixed history, the post-trade position depends on only finitely many of today's coordinates. That already gives a [transcript implementation](../Rati/LogicalInduction/CompactAnnouncementPlay.lean), but one exact rational reply can have infinitely many continuations. A bound on the number of days would not itself bound that branching.

Assume local finite upside. Give a winning position an extra $\epsilon=6d>0$ in cash. The [compression proof](../Rati/LogicalInduction/CompactAnnouncementCompress.lean) proceeds by induction on the winning strategy.

1. Pick finitely many live test worlds $T$ that sample the possible bounded marks and differences on this support to precision $d$ whenever their sample magnitudes are at most $1+6d$.
2. Where the old strategy wins now, some sample of the new position reaches $1+4d$. Otherwise all old marks lie in $[0,1]$. Group those rows into finitely many cells of width at most $d$ at each sample.
3. For each occupied cell retain one actual position from the old strategy and endow it with $d$ of extra cash. Its continuation has a finite certificate by induction. At a new quote, switch to a retained position $B$ only if the actual new position $A'$ satisfies
   $$
   4d\le A'(w)-B(w)\le6d\qquad(w\in T).
   $$
   Sampling the difference ensures $A'$ dominates $B$ in **every** live world. Every row in the cell passes this test for its representative.
4. Take the maximum depth over the retained continuations. A [finite binary choice](../Rati/LogicalInduction/CompactAnnouncementChoose.lean) on the preceding row selects a funded continuation. If there is none, trading stops. On allowed paths that case has already hit the target.

The resulting [certificate](../Rati/LogicalInduction/CompactAnnouncementFinite.lean) has finite depth, finite branching and finite test sets. [Its program](../Rati/LogicalInduction/CompactAnnouncementDeadline.lean) remains funded at every date, even off the menus and after the deadline. Verifying a node still quantifies over all live worlds and rational quotes. Finite syntax alone does not decide those predicates.

It follows that if a fixed $c>0$ survives every finite horizon, $c/2$ survives indefinitely. An eventual win at $c/2$ would give a finite certificate at $c$. Conversely an indefinite defense already works at each finite horizon.

## How much of the menu matters?

A [single scalar comparison](../Rati/LogicalInduction/CompactAnnouncementConstraint.lean) $x(p)\le0$ describes the rows that pass a given node. Finite conjunctions use maximum and disjunctions use minimum. This gives two further reductions.

* [One comparison per date](../Rati/LogicalInduction/CompactAnnouncementEnvelope.lean). If protection fails, one can **enlarge** each $D_i$ to the rows passing one scalar comparison and retain failure. Take a certificate from day $n$ with stake $1/(n+1)$ for every $n$. Date $i$ needs only the finitely many certificates with $n\le i$. A defense from any positive stake would still work after waiting long enough to cover one of them.
* [Numerical closure](../Rati/LogicalInduction/CompactAnnouncementClosure.lean). Add every rational row approximable to arbitrary precision on each finite set of coordinates. The inequalities above are closed under these limits, so every certificate is preserved exactly. Joint protection is invariant.

The first reduction allows a different finite set of claims on every date. There need be no fixed finite sublanguage that suffices forever. The second reduction concerns rational limit rows. It makes no assertion about adjoining irrational prices.

## Why the extra cash matters

There is one claim, paying $w$ in world $w$. On date $n$ take
$$
 W_n=[\ell_n,1]\cap\mathbb Q,\qquad
 \ell_n=\frac13-\frac1{n+3},\qquad D_n=(0,1/2)\cap\mathbb Q.
$$
The same menu applies every day. From **every** starting date the [cash thresholds](../Rati/LogicalInduction/CompactAnnouncementEndpointBoundary.lean) are exact.

| Initial cash | Can the trader win eventually? | Can it impose a deadline? |
| --- | --- | --- |
| $0<c<1/4$ | No | No |
| $c=1/4$ | Yes | No |
| $c>1/4$ | Yes | Yes |

**Market.** Through date $N$ keep the price $q=1/4+(3/4)\ell_N$. For every live $w$ on any of these dates, $(4q-w)/3$ is also live. Each solvent affine position costs at least a quarter of its payoff at $w$, since $q$ is the corresponding convex combination. Self-financing keeps its cost fixed. [No deadline works](../Rati/LogicalInduction/CompactAnnouncementEndpoint.lean) at a quarter.

**Trader.** [Buy half a share](../Rati/LogicalInduction/CompactAnnouncementEndpointTrade.lean) at $p<1/2$. Keep the change $\delta=1/4-p/2>0$. Wait until $\delta+3\ell_t/2\ge1/2$, then buy one more share. Even at the lowest payoff the book stays solvent. At $w=1$ it is worth more than one. Both bids taper off for expensive off-menu quotes to guarantee solvency. The waiting time can grow without bound as $p$ approaches $1/2$.

**Closure.** At $q=1/2$ the market's convex combination works forever. [Adding this price](../Rati/LogicalInduction/CompactAnnouncementEndpointClosure.lean) changes the eventual result **only** at a quarter. The smaller stakes already suffice for joint protection on the open menu.

Compare the [expiry example](LOGICAL_PRICE_GAME.md#can-every-finite-horizon-be-defended-without-an-indefinite-defense) for traders who can make exact decisions on today's price. There every positive stake loses eventually, despite a quarter surviving each finite horizon. The restriction on responses **today** is doing real work.
