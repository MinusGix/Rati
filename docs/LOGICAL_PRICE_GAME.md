# A game for choosing prices

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Two-sided evidence](LOGICAL_TWO_SIDED.md) · [Compactness](LOGICAL_COMPACTNESS.md) · [All schedules](LOGICAL_UNIVERSAL.md) · [What traders see](LOGICAL_PRICE_ACCESS.md) · [Orders announced first](LOGICAL_ANNOUNCEMENTS.md)

When a price has to come from a fixed menu, can we defend it against traders who see today's quote before placing their orders? The answer can be read from a game with just two moves per day. The game uses the live worlds and the permitted quotes. It does not quantify over programs.

## Play one turn

A position $A$ consists of cash and a finite portfolio. Write $A(p)$ for its value at a quote vector and $A(w)$ for its value at a world. The trader enters day $n$ holding $A$.

1. The market chooses any permitted row $p\in D_n$.
2. The trader chooses any $B$ with $B(w)\ge0$ in every $w\in W_n$ and **strictly cheaper** than the incoming position, $B(p)<A(p)$.

The trader wins immediately if $B(w)>1$ in **some** live world. Otherwise carry $B$ to the next date. The trader may discard the saving in this abstract game. The trading strategy that realizes the game keeps it as cash.

Let $G_k(n,A)$ mean that the trader can force a win within $k$ turns. Set $G_0$ to false. The recursion is

$$
G_{k+1}(n,A)\iff
\forall p\in D_n\ \exists B\quad
B(p)<A(p),\quad B|_{W_n}\ge0,\quad
\bigl[(\exists w\in W_n,\ B(w)>1)\ \lor\ G_k(n+1,B)\bigr].
$$

The **same** starting date and **same positive** cash stake must survive every finite horizon. A stake that tends to zero as the horizon increases does not pass.

## The alternative

Assume that from some date on every coordinate has finitely many permitted quotes, and each row set is closed under finite agreement. A product of finite menus has this property, including when the menus vary by date and claim. A joint constraint can link any number of claims. Suppose the condition starts at $t$.

[`Game.viable_iff_finite`](../Rati/LogicalInduction/CompactGameFinite.lean) and [`Game.criterion`](../Rati/LogicalInduction/CompactGameCriterion.lean) give the following test.

* Every $D_n$ is nonempty.
* On every $W_n$, any portfolio with a floor has a finite ceiling.
* There are $m\ge t$ and rational $c>0$ with $\neg G_k(m,c)$ for all $k$, starting with cash only.

These three conditions together are equivalent to **each** of the following guarantees.

| What is fixed before prices are chosen | What the market can guarantee |
| --- | --- |
| One continuous expression strategy with a one-unit loss bound on all histories | Some permitted history prevents exploitation. |
| A countable family of adaptive policies | A single permitted history protects the whole family. |
| A countable family of arbitrary causal traders | A single permitted history protects the whole family, even if their responses to prices are discontinuous. |
| A description from which each requested order at a fixed history can be obtained by finite reads | The market can choose each whole price row by finite reads of the description. |

If any condition fails, one continuous expression strategy can force unbounded gains across **all** permitted histories. It loses at most one on **every** price history. For each target, a common deadline works across markets, with the witness date and world allowed to differ.

With [full access to a row](LOGICAL_PRICE_ACCESS.md#full-access), the game itself works for arbitrary menus. Closed grids here justify the reduction to finite horizons and continuous orders.

The theorem needs no contraction of uncertainty, no per-claim bounds, no persistent world, no countable claim language and no reference market. The game at a finite horizon can still have infinitely many moves. The equivalence alone supplies no decision algorithm.

## Why the two directions meet

### The defending market

[The game](../Rati/LogicalInduction/CompactGame.lean) defines a win as membership in the least class closed under the turn rule. Outside that class, some price defeats every permitted trader reply. Any such price must give nonnegative value to every solvent position on live evidence. A negative price would let the trader buy enough of that position to finance more than one unit of cash.

Give each trader a separate account for every proposed positive integer loss bound. [Account $i$](../Rati/LogicalInduction/CompactBarrierAccounts.lean) enters on date $i$ with allocation $w_i=2^{-(i+2)}$. Its marked position consists of the proposed deposit plus cumulative trading profit, scaled down according to its value on entry. Retire the account if its loss bound is violated. Some account stays active forever for any trader with bounded losses. Each day's book contains only finitely many accounts.

[Reserve](../Rati/LogicalInduction/CompactGameCash.lean) three times the next allocation in cash. The release of reserve from one turn to the next strictly exceeds the new account's cost. Existing accounts have the same quoted value before and after that day's trades, except for retirements, which only lower the total. Thus the scaled aggregate book is a legal, strictly cheaper move. The defense [bounds its value in every live world](../Rati/LogicalInduction/CompactGameDefense.lean). Nonnegativity then bounds each account separately. The one-date test handles the finite initial period.

The [selection rule](../Rati/LogicalInduction/CompactGameSelect.lean) quotes before seeing any order on the new date. It only needs past orders from the finitely many accounts admitted so far. This is why even discontinuous reactions to the current price are allowed.

### The winning trader

A particular switch of position uses only finitely many prices. A [finite cover](../Rati/LogicalInduction/CompactGameCover.lean) of the permitted rows therefore supplies all needed replies. The strict gap for each reply has a positive minimum wherever it is positive on the permitted rows. A continuous expression can make an exact binary choice there.

[Switching](../Rati/LogicalInduction/CompactGameOrders.lean) from $A$ to $B$ buys the difference in shares. The resulting marked wealth is $B(w)+A(p)-B(p)$. Where a reply is cheap the saving is positive. Off the permitted grid the expression can [mix entire continuations](../Rati/LogicalInduction/CompactGameReply.lean), keeping them solvent. On the grid it always selects one continuation outright.

The finite cover also gives a common bound on the number of turns. If no positive stake is defensible on any tail, [rescale and pool](../Rati/LogicalInduction/CompactGameCompile.lean) a sequence of such wins with delayed activation. This yields one trader and one total unit of risk.

## A test using only capital at each price

In the [credit formulation](../Rati/LogicalInduction/CompactGameCredit.lean), assign a set $L_n(p)$ of amounts to each permitted row. For each $c\in L_n(p)$ test every solvent $B$ with $B(p)<c$. Require

* $B(w)\le1$ for every live $w$,
* some $r\in D_{n+1}$ with $B(r)\in L_{n+1}(r)$.

The game has a defense precisely when such a system admits some positive amount somewhere, subject to the same nonempty rows and local upside tests. Once $p$ has been chosen, only the incoming **value** at $p$ matters. The largest system consists of all defensible amounts at each quote. These sets are downward closed and contain any rational endpoint approached from below. No real supremum is needed.

A useful special case is the [barrier certificate](../Rati/LogicalInduction/CompactBarrier.lean). Suppose all permitted quotes satisfy $B(w)\le (K+1)B(p)$ for every solvent position. Find a function $b_n(p)\le1$ with some initial value at least $1/2$. From any quote where $B(p)\le b_n(p)$, require a next quote $r$ with $B(r)\le b_{n+1}(r)$. Then the credit levels $(K+1)c\le b_n(p)$ work. The function can be negative on unreachable rows.

### When can the market repeat one row?

For a stationary live set and price menu, [defending a stake $c>0$](../Rati/LogicalInduction/CompactGameDepth.lean) is equivalent to the existence of one permitted price $p$ such that $c\,B(w)\le B(p)$ for every solvent $B$ and live $w$. A first quote must already satisfy that condition. Repeating it works indefinitely. For a fixed menu, [eventually stable live payoff profiles](../Rati/LogicalInduction/CompactGameStableProfiles.lean) likewise turn viability into existence of a constant universal market. A stable set of payoff profiles can come from different worlds on different dates.

With [unit peaks for arbitrary finite lists of profiles](LOGICAL_SUBLANGUAGES.md#does-the-order-of-play-matter), viability itself forces finite stabilization. Compare [the announcement test](LOGICAL_COVERAGE.md) in which different worlds can use different rows.

## When must prices depend on the traders?

Under [contraction](LOGICAL_TWO_SIDED.md#when-one-market-suffices) the game has a stronger implication. One can choose a permitted market before seeing any traders and protect every schedule on that same market. **Uniform resolution at each starting date does not suffice** for this implication.

The [checked example](../examples/LogicalPriceGame.lean) has just one claim, paying $w$ in world $w\in\mathbb Q$. In block $b$ let

$$
r=2^{-b},\qquad \lambda=16\cdot2^b,\qquad L=\lambda^2 .
$$

The live worlds form the interval $[-r,r]$ for $L$ dates. At tick $0\le t<L$ the normalized price $x=p/r$ must equal $j/L$, where $|x|\le1/2$ and the integer $j$ has the parity of $t$. [Every grid is finite](../Rati/LogicalInduction/CompactSlowGrid.lean). Each time uncertainty halves the [block length](../Rati/LogicalInduction/CompactSlowClock.lean) quadruples. Any fixed starting date admits simultaneous resolution to arbitrary precision. Zero would be a safe constant price [without the menu constraint](../Rati/LogicalInduction/CompactSlowInterval.lean).

**Choose the traders first.** A solvent position has normalized value $A+Bx$ with $|B|\le A$. Its maximum live value is at most four times its value at any permitted quote. At tick $t$ use the capital bound

$$
b_t(x)=1-\frac{4-t/L}{\lambda}-\lambda x^2.
$$

If a solvent position fits, then $|x|\le1/4$ and $|B|\le2$. Inside the block both neighbors $x\pm1/L$ are allowed. The mean change in the position plus the quadratic penalty is $\lambda/L^2$, exactly the amount released from reserve. At least one neighbor works. At the block boundary return to zero. The cost of moving to zero is at most $2|x|\le\lambda x^2+1/\lambda$. The remaining reserve is at least $3/\lambda$ and the next block needs $2/\lambda$. This [calculation](../Rati/LogicalInduction/CompactSlowReserve.lean) gives a [defense](../Rati/LogicalInduction/CompactSlowBarrier.lean) of **one eighth from date zero, at every horizon**.

**Choose the prices first.** Every internal night forces a move of at least $1/L$ in normalized price. Holding $1/(2r)$ shares has unit spread and gives relative variation at least $(L-1)/(2L)$ per block. This contradicts the [vanishing tail variation](../Rati/LogicalInduction/CompactSlowVariation.lean) necessary for universal safety. The schedule witnessing failure may depend on the entire price path.

Thus [every countable family can be protected](../Rati/LogicalInduction/CompactSlowSeparation.lean), even with arbitrary causal reactions. No one path protects every schedule. The summable budget for future floors also fails in this example. A positive answer to the game allows a choice of **direction** after seeing the current positions, which a fixed history cannot make.

## Can every finite horizon be defended without an indefinite defense?

**Yes, even with prices and payoffs in $[0,1]$.** In the [expiry example](../examples/LogicalExpiry.lean), only one coordinate takes infinitely many prices on each date. The joint sets of quotes are closed under finite agreement.

[Live worlds](../Rati/LogicalInduction/CompactExpiry.lean) on day $n$ have all payoffs equal to ½ except for a single coordinate $k$, whose value is zero or one. The exceptional coordinate can be $0$ or any $k>n$. Thus claim $0$ stays open and claim $k>0$ settles at ½ on date $k$.

The market picks any $j\ge n$. The allowed row $p_j$ differs from the all-½ row $z$ at just two entries,

$$
p_j(0)=\tfrac12+\tfrac1{j+8},
\qquad p_j(j+1)=\tfrac58.
$$

The marker $p_j(0)$ identifies $j$. If a row agrees with permitted rows on every finite set, agreement on coordinate $0$ fixes the index, and agreement on each pair $\{0,i\}$ fixes the rest of the row.

### A common stake for all finite tests

For a solvent position $B$ put $X=B(z)$. The two live endpoint worlds for each open coordinate $i$ force $|B_i|\le 2X$ for the number of shares $B_i$. It follows that $B(w)\le 2X$ everywhere live. Both price displacements are at most ⅛, so $B(p_j)\ge X/2$. Therefore $B(w)\le4B(p_j)$ at every permitted quote.

In a game starting at $n$ with $k$ turns, quote $p_{n+k}$ throughout. Each switch strictly reduces the value at that fixed price. [A quarter unit of cash suffices](../Rati/LogicalInduction/CompactGameWindow.lean) to keep all live marks at most one. This works for every start date and every finite horizon. For actual trades, a stronger bound holds. For **each deadline** $N$ one permitted market caps the profit of **every** trader funded with one unit at three through date $N$.

### A win with no common deadline

[Sell one share](../Rati/LogicalInduction/CompactExpiryGame.lean) of claim $j+1$ against $25/16$ cash. This position is solvent, costs $15/16$ today and is worth $17/16$ at every quote on date $j+1$. Reinvest then. Each wait is finite, and the choice of market controls its duration.

More generally, [`Renews.wins`](../Rati/LogicalInduction/CompactGameWait.lean) applies whenever each permitted row offers a solvent position costing strictly less than one that will be quoted at least $d>1$ on some later date. The factor is common. The date can depend on the row. Halving the remaining cash saving at each intermediate step pays for the game's strict inequality, however long the wait. With live evidence, every positive cash stake wins from every starting date.

In this example the infinite game fails for the market. There is a single funded causal exploiter with finite exact reads. Its gains have no deadline common to all markets. The [same example with one yes or no report](LOGICAL_CONCEPT_TESTS.md#can-a-constant-answer-change-the-result) isolates why completing the prices can reverse this conclusion.
