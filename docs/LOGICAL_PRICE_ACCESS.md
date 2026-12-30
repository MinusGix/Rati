# How much of a price can the trader use?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Price game](LOGICAL_PRICE_GAME.md) · [Linked prices](LOGICAL_TWO_SIDED.md) · [Signals](LOGICAL_SIGNALS.md) · [Named observations](LOGICAL_CONCEPT_TESTS.md)

The price game can be applied to a **different set of rows** depending on the trader's observations. The final market must always use rows from the original menu.

## Three tests with complete information about the truth

Suppose the only live world has known payoff row $v$ on every date. All three guarantees below require a nonempty menu $D_n$ every day. They differ on what has to hold at **every sufficiently late date**.

| Traders to protect together | Required of each late menu |
| --- | --- |
| Countably many arbitrary causal traders | $v\in D_n$. |
| Countably many causal traders, each using finitely many exact observations today | Every finite set of coordinates of $v$ can be matched together by a row in $D_n$. |
| Countably many adaptive policies with continuous expression orders today | Every finite set of coordinates of $v$ can be approximated together to every positive tolerance by a row in $D_n$. |

The middle equivalence here uses a countable language. The outer two have no such restriction. The [first two proofs](../Rati/LogicalInduction/CompactGameKnown.lean) use that a defensible price must give a nonnegative value to every solvent gamble. With a known payoff, taking both signs of a claim minus its payoff forces equality. For the [last proof](../Rati/LogicalInduction/CompactGameApproximate.lean), a finite collection of portfolios can be priced to prescribed precision by controlling their joint finite support. Arbitrarily large multiples of single claims give the converse.

### Two strict separations

In both [checked examples](../examples/LogicalObservations.lean) all payoffs are zero.

1. **One hidden positive quote.** There are countably many claims. An allowed row has exactly one price equal to one and all others zero. Every finite set of zeros extends to such a row. A market can therefore protect any countable family of finite observers. A full-row trader sells at the unique positive entry for a sure unit gain each day. This menu is finite in each coordinate and fails closure under finite agreement.
2. **One arbitrarily small positive quote.** There is one claim. Every positive rational price is allowed. A finite observer can sell $1/p$ units at any $p>0$ and trade nothing elsewhere. The position has unbounded size near zero. Continuous expression orders must also be defined at zero and can be answered by taking the price sufficiently small. One market can handle a whole countable family of adaptive policies.

## Arbitrary evidence

### Full access

On **arbitrary** menus, [`Game.causal_exact`](../Rati/LogicalInduction/CompactGameCausal.lean) makes protection of every countable causal family equivalent to [viability](LOGICAL_PRICE_GAME.md#the-alternative) on the actual menus. If it fails, a **single** causal trader with loss at most one on every history defeats every allowed history. A separate choice of market for each such trader therefore suffices to prove joint protection. The positive direction gives a selector with finite reads from the family description.

Use the least class of winning positions closed under the turn rule. In this version there is no assumption that a common finite horizon captures each win. [Pick](../Rati/LogicalInduction/CompactGamePick.lean) the continuation at the observed row and [trade the difference](../Rati/LogicalInduction/CompactGameSwitch.lean) between successive positions. To turn wins into exploitation, [start account $i$ on date $i$](../Rati/LogicalInduction/CompactGameLaunch.lean), risking $2^{-(i+1)}$. Each account can continue indefinitely. Only finitely many contribute to any day's order.

### Exact finite observations

Write $\widehat D_n$ for all rows that match some row in $D_n$ on each given finite set of coordinates. Different sets can use different matching rows. Replace $D_n$ by $\widehat D_n$ **in the game**.

On a countable language [`Game.local_criterion`](../Rati/LogicalInduction/CompactGameObservers.lean) equates viability of this completed game with both of the following.

* Each single funded causal trader, whose order at each input is determined by finitely many exact entries of the whole history, can be protected on some allowed market.
* Any countable family using finitely many exact observations today can be protected together, even with **unrestricted** access to the strict past.

The observations can depend on earlier answers. Locality must hold even on histories outside the menu. A search for the unique positive quote that never terminates at the zero row would violate this condition.

The [negative proof](../Rati/LogicalInduction/CompactGameHull.lean) uses a finite certificate of either a cheap move or exclusion from the completed menu. On a countable language, [take the first sufficiently long prefix](../Rati/LogicalInduction/CompactReadsChoice.lean) and choose one answer for that whole prefix. No computation bound is claimed.

When each coordinate has finitely many allowed quotes on every sufficiently late date, [`Game.FiniteQuotes.criterion`](../Rati/LogicalInduction/CompactGameObservers.lean) works on **arbitrary languages**. It gives the same test for continuous expression strategies and for adaptive policies. The completed rows form closed grids, so failure gives a common deadline for each profit target.

With **expression orders on today's prices**, the [announcement game](LOGICAL_ANNOUNCEMENTS.md) works for arbitrary rational menus on arbitrary languages. It allows all adaptive choices based on the past and gives a finite deadline for each gain when protection fails.

For [infinitely many winning tickets](LOGICAL_SUBLANGUAGES.md#does-the-order-of-play-matter) the numerical completion is already the entire unit cube. The ability to switch holdings discontinuously while controlling costs still defeats all prices. Announcing a continuous expression lets the market answer any countable adaptive family on exactly the same evidence and prices.

### Why an imaginary price can work

Start with a market defending the completed game and call its current row $p$. Simulate the traders on the actual history published so far. Ask the first $n+1$ traders on date $n$ for their response to $p$. [Match](../Rati/LogicalInduction/CompactGameToday.lean) both the finitely many inputs determining those orders and the finitely many coordinates they trade. This gives a genuinely permitted row $r$ with the same orders and the same costs.

At later dates traders can read **every** entry of the actual past. They might detect that it differs from the simulated market. Their reaction is included in the [simulation](../Rati/LogicalInduction/CompactGameReplay.lean). The defense applies to the resulting causal traders. It never assumes those histories remain indistinguishable.

In fact, for the orders actually placed at $r$, [summable cost discrepancies](../Rati/LogicalInduction/CompactGameCost.lean) suffice. The two runs trade identical portfolios, so payoffs cancel from the comparison. Each trader has only finitely many dates before activation. For [uniform selection](../Rati/LogicalInduction/CompactGameDescribe.lean), assume today's response function at each fixed history is determined by finite reads of the description. Reading an adaptive policy's day strategy suffices.

Even if **every finite horizon** passes the game test, the limit can matter. In the [expiry example](LOGICAL_PRICE_GAME.md#can-every-finite-horizon-be-defended-without-an-indefinite-defense), all prices are bounded and only one coordinate has an infinite menu. Finite exact observers can exploit the market. The numerical completion adds one row that protects every trading schedule. [One report](LOGICAL_CONCEPT_TESTS.md#can-a-constant-answer-change-the-result) excludes that row.
