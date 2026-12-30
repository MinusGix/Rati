# Can a trader gain from remembering earlier prices?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Rules of the game](LOGICAL_ANNOUNCEMENTS.md) · [The unit stake](LOGICAL_CASH.md) · [Lean examples](../examples/LogicalCoverage.lean)

**For shrinking convex price menus, a failure of joint protection can be detected by a single expression trader reading only today's prices.** This is an existence result. The trader can depend on the entire problem, including future evidence. Its order on a given day consults no earlier quotes.

The test also answers a quantitative question. Fix a day $n$ and a rational $c>0$. Is it possible to keep the trader's capital at most one in every live world forever, for **each** positive starting stake strictly below $c$? We can answer by pricing finite lists of portfolios at individual dates. There is no search over trading histories in this test.

For [moving menus](LOGICAL_CHAINS.md) a comparable result uses a chain of purchases. Distinguishable pieces can instead require [memory of earlier quotes](LOGICAL_PORTFOLIO_TREES.md). See the [interval calculation](LOGICAL_INTERVAL.md) for what happens at the exact threshold.

## Which price comparisons matter?

An affine portfolio $a$ consists of cash and finitely many rational share holdings. Let $a(w)$ denote its payoff and $a(p)$ its price. It is solvent on day $i$ if $a(w)\ge 0$ throughout the live set $W_i$. Write $D_i$ for the allowed rows of rational prices, which can link many claims.

**Support at $c$ on day $i$.** For each live $w$, each finite list $T$ of solvent portfolios and each rational $\epsilon>0$, there must be a row $p\in D_i$ satisfying

$$
a(p)+\epsilon \ \ge\ c\,a(w) \qquad\text{for every }a\in T.
$$

The order of the quantifiers matters. A different $w$ can use a different price. All the portfolios chosen for **one** $w$ must pass at the **same** price. A market forced to post one price that covers all worlds simultaneously faces the [stronger center condition](LOGICAL_SUBLANGUAGES.md#does-the-order-of-play-matter).

For example, take two mutually exclusive outcomes and one share paying one on the first outcome. Restrict its price to $[1/4,3/4]$. Each world can get weight $3/4$ by choosing its own endpoint. Every solvent payoff has the form $u,v\ge 0$ on the two outcomes and costs $pu+(1-p)v$. A share or its complement rules out any larger fraction. One quote chosen for both outcomes can cover at most $1/2$.

## The theorem

Suppose the sets $W_i$ decrease. On a tail beginning at $n$, impose two assumptions.

* For each claim, its payoff is bounded in absolute value on $W_n$. The bound can depend on the claim.
* After [numerical closure](LOGICAL_ANNOUNCEMENTS.md#how-much-of-the-menu-matters), the price menus shrink and contain all finite rational probability mixtures of their own rows. One can [check the inclusions by approximation](../Rati/LogicalInduction/CompactAnnouncementCoverageConvex.lean) on the original menus.

Prices themselves can be unbounded. There is no limit on the number of claims or worlds. As in the [announcement theorem](LOGICAL_ANNOUNCEMENTS.md#the-test), check local upside at **every** date. Any portfolio bounded below on that day's live set must also be bounded above. This follows from the payoff bounds on the tail.

With a live world at each date, the [capital theorem](../Rati/LogicalInduction/CompactAnnouncementCoverageCut.lean) gives three equivalent conditions.

1. Every stake $0<d<c$ can be defended indefinitely starting on day $n$.
2. Every such $d$ survives a single turn on **each** day $i\ge n$.
3. Every day $i\ge n$ passes the support test at $c$.

The strict inequality in the first two lines is intentional. [An open interval](LOGICAL_ANNOUNCEMENTS.md#why-the-extra-cash-matters) permits defense through any preselected horizon at the critical stake yet permits an eventual win there.

For the **existence of a protected market**, require nonempty menus and local upside everywhere. Then the following three conditions coincide, including when the live worlds eventually run out.

* Some $c>0$ passes the support test from some date onward.
* Every globally backed static expression strategy can individually be answered by some permitted market.
* Every countable family of adaptive expression policies can be answered by one permitted market.

When these fail, [one trader](../Rati/LogicalInduction/CompactAnnouncementCoverageStatic.lean) with a unit loss budget, reading just today's prices, wins with a common deadline for each target. The deadline may depend on the target. The existence of such a trader makes no claim about efficient discovery. The implication from successful individual answers to the portfolio test uses **neither** tail assumption.

## Why necessity does not need convexity

Fix a live world $w$. Suppose every permitted $p$ fails some member of $T$ by more than $\epsilon$. Define

$$
u_a(p)=[c\,a(w)-a(p)]_+,\qquad b_p=\sum_{a\in T}u_a(p)\,a .
$$

The [weighted purchase](../Rati/LogicalInduction/CompactAnnouncementCoveragePanel.lean) satisfies

$$
c\,b_p(w)-b_p(p)=\sum_{a\in T}u_a(p)^2.
$$

Buy the shares of $b_p$ divided by $\epsilon^2+b_p(w)$. Cash cancels from the trading gain. This reciprocal can be expressed using the protected inverse since $b_p(w)\ge0$. The portfolio costs at most $c\,b_p(w)$ before dividing, so the order leaves every live mark nonnegative even at forbidden prices. At a permitted row the sum of squares exceeds $\epsilon^2$. The capital at $w$ then exceeds one. Fixing $w$ first is what makes all the purchases help the same objective.

A finite list has a finite maximum payoff at $w$, so passing at every smaller stake implies passing at $c$ with any positive tolerance. For joint protection, if no uniform stake survives the single turns, schedule a one-day attack for each integer $j$ on a date at least $j$. Spend at most $2^{-(j+1)}$ of risk on it and aim above $j+1$. Pool all attacks. Each day needs only a finite sum, the total risk is at most one, and later losses cannot erase the witness on its scheduled date.

## Why sufficiency needs an overnight argument

Suppose first that prices are bounded separately on each coordinate. There is an even shorter [single-portfolio test](../Rati/LogicalInduction/CompactAnnouncementCoverageDepth.lean). If a solvent portfolio costs at most $K>0$ at **every** permitted price, require $c\,a(w)\le K$ at every live $w$. Support implies this by applying it to a singleton and sending the tolerance to zero.

Start from $d<c$ and keep the current book worth at most $x<c$ at **every** permitted price, initially $x=d$. Treat the allowed rows themselves as possible payoffs. The [mixture theorem](LOGICAL_CASH.md#why-mixtures) lets the market answer the announced order with gain at most $(c-x)/2$ when valued at any such row. The updated cap $(c+x)/2$ remains below $c$. The single-portfolio test now keeps every actual mark below one. As the next menu shrinks, the cap remains true overnight. The proof only needs this preservation of portfolio bounds, called `Carries` in Lean.

For unbounded prices, two additional steps matter.

1. Restrict attention to a [finite language](LOGICAL_SUBLANGUAGES.md). If claim $j$ has absolute payoff bound $M_j$, add the solvent portfolios $M_j\pm e_j$ to every test. A tolerance at most one forces $|p_j|\le M_j+1$. Intersecting the allowed menus with this fixed box preserves support and nesting. On closed convex menus this [restriction](../Rati/LogicalInduction/CompactAnnouncementCoverageBounds.lean) retains convexity.
2. If the original language admitted a win at $d<c$, an intermediate stake would give a finite certificate. Such a certificate survives numerical closure and restriction to a suitable finite language. Step 1 and the overnight argument rule that out.

Bounded **prices** can thus be exchanged for simultaneous portfolio tests. Bounded **payoffs** play another role. An unbounded claim may serve as a signal even when no solvent trader can hold it. The [unbounded signal example](LOGICAL_LAWS.md) gives the exact rate at which the pricing error must vanish.
