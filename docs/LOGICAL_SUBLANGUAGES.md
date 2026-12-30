# How small can a counterexample be?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [The announcement game](LOGICAL_ANNOUNCEMENTS.md) · [Concepts as portfolios](LOGICAL_DICTIONARY.md) · [Lean examples](../examples/LogicalTickets.lean)

A language can have uncountably many claims, and a critic can choose what to trade after observing the whole published past. Does an example where protection fails have to be that large?

**A countable sublanguage captures the entire schedule of defensible stakes.** For finite sublanguages the starting date and the stake must be uniform. One collection of winning tickets shows exactly why.

Restricting the claim language and restricting which past price observations are stored are different operations. For the latter see [portfolio trees](LOGICAL_PORTFOLIO_TREES.md).

## What counts as the same language?

The evidence consists of shrinking sets $W_i$ of live worlds, with rational payoff vector $v_w$ for world $w$. The allowed price rows at date $i$ form $D_i$. A [translation](../Rati/LogicalInduction/CompactAnnouncementTranslation.lean) gives each new claim an affine recipe in old claims, using finitely many shares and cash. Recipes may change by date. Two checks matter.

* On live worlds the recipe has the new claim's payoff.
* On allowed rows evaluating all the recipes together produces an allowed row in the new system.

Substituting into the announced expressions preserves the cost-adjusted gain exactly. A new-system win therefore gives an old-system win, even with a deadline. [Credit](../Rati/LogicalInduction/CompactAnnouncementTranslationCredit.lean) at $(n,c)$ travels the other way. This means all menus are nonempty, lower-bounded portfolios have finite upside at every date, $c>0$ and cash $c$ is defensible indefinitely from $n$. Two translations in opposite directions give identical credit schedules. No inverse on syntax is required.

In particular, to retain a set $S$ of claims, [project each entire row](../Rati/LogicalInduction/CompactAnnouncementLanguage.lean) to $S$. Taking independent coordinate ranges would drop links between quotes. A definition of a concept by its payoffs alone also leaves open which quotes for the concept are permitted.

## Finite or countable?

The following are equivalent to joint protection against countably many adaptive expression policies.

| Reduction | What must hold |
| --- | --- |
| [Finite](../Rati/LogicalInduction/CompactAnnouncementLanguageUniform.lean) | There exist $n,c$ giving credit on **all** finite projections. |
| Finite in time and language | The nonempty-menu and local upside checks hold, and one positive stake at one start survives every finite horizon on every finite projection. |
| [Countable](../Rati/LogicalInduction/CompactAnnouncementLanguageCore.lean) | Every countable projection permits joint protection. The dates and stakes can vary freely. |

A [finite certificate](../Rati/LogicalInduction/CompactAnnouncementLanguageCertificate.lean) survives restriction to **some finite set and all its supersets**. Keep every claim used by the orders, their prices, the initial position and all the finite continuation tests. If the full language loses from a smaller stake, the cash difference gives such a certificate at the proposed uniform stake. Hence credit at $c$ for all finite projections guarantees credit at each $0<d<c$ for the full language.

For an [exact win](../Rati/LogicalInduction/CompactAnnouncementLanguageCountable.lean), no cash difference is necessary. Although the entire price vector can take uncountably many values, an order and its resulting holdings use finitely many rational inputs. Only countably many different **post-trade positions** can arise. Retain a continuation for each resulting position and take their countable union, inducting over the winning strategy. This also works when there is no common time bound.

There are only countably many pairs of dates and rational stakes. Include witnesses to failed local upside and empty menus as needed. The resulting countable set and **every larger sublanguage** have exactly the full credit schedule. The set depends on the problem. Nothing here supplies a procedure for discovering it.

## A numerical failure of uniformity

Let every world $w\in\mathbb N$ stay live forever. Ticket $j$ pays one if $w=j$ and zero otherwise. Post the single row $p_j=2^{-(j+1)}$ every day.

| Traded tickets | Largest defensible starting stake |
| --- | ---: |
| None | $1$ |
| $0$ | $1/2$ |
| $0,1,2$ | $1/8$ |
| Any nonempty finite set $F$ | $2^{-(1+\max F)}$ |
| All tickets | No positive stake |

A single share of the last ticket bounds the stake above. For the converse, [price the book](../Rati/LogicalInduction/CompactTicketsMass.lean) using the first $k=1+\max F$ worlds and a residual world where none of those tickets pays. The residual mass is $2^{-k}$ and all the earlier masses are at least that large. This also covers a set with gaps. Every nonnegative payoff therefore costs at least $2^{-k}$ times any of its live values.

[Each finite restriction](../Rati/LogicalInduction/CompactTicketsFinite.lean) admits even a constant market safe against **all** trading schedules. On the [full language](../Rati/LogicalInduction/CompactTickets.lean) a funded expression program defeats the posted market. Every ticket has positive price. What vanishes is a common lower bound.

## Does the order of play matter?

For stationary evidence and menus, posting a price **before** the trader chooses forces a single $p$ satisfying $a(p)\ge c\,a(w)$ for **all** nonnegative portfolios and all live $w$. This [center condition](../Rati/LogicalInduction/CompactGameDepth.lean) is also sufficient by repeating $p$. With just one permitted price the [announcement game gives exactly the same result](../Rati/LogicalInduction/CompactAnnouncementPosted.lean) for every positive stake.

Now keep the tickets and evidence fixed and free the prices to range over the full rational unit cube.

* An announced expression order can be [approximately cleared](LOGICAL_CASH.md#why-mixtures) to arbitrary accuracy. Every stake strictly below one is safe, and one loses since different tickets can win. The market can protect any countable family of adaptive expression policies.
* A price-first market cannot supply a center. For any finite set of tickets, the sum of their prices must be at most one, yet each would have to cost at least $c$. For the actual trader class, [one funded causal trader](../Rati/LogicalInduction/CompactGameUnit.lean) defeats every market even with the **empty** extra report language. It can change its holdings discontinuously today subject to the [cost control condition](LOGICAL_CONCEPT_TESTS.md). The distinction is in how orders can react to prices.

More generally, suppose any finite list of distinct live payoff profiles admits nonnegative affine portfolios with a unit peak at each of them and sum at most one everywhere live. Bounded languages with [tradeable products](../Rati/LogicalInduction/BooleanFrontierPortfolio.lean) have this property. Price-first viability then forces [finitely many live profiles on some date](../Rati/LogicalInduction/CompactGameStableProfiles.lean). With unit payoffs and the full cube this is sufficient. A uniform average over the eventually stable profiles works. In a stationary live problem with $N$ profiles the exact price-first condition is $cN\le1$.

For an intermediate case in which the defending price can depend on the intended winner, see the [portfolio support theorem](LOGICAL_COVERAGE.md).
