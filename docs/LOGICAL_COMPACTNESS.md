# When do finite market tests suffice?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Trader classes](LOGICAL_TRADER_CLASSES.md) · [Computable search](LOGICAL_COMPUTABLE_SEARCH.md) · [Worked counterexample](../examples/LogicalCompactness.lean)

A trader can fail to exploit for two different reasons. Its gains might be bounded, or its losses might be unbounded. The first can be tested by proposing a fixed ceiling. The second needs care. A loss promised after the end of every finite trial can disappear from the chosen infinite path.

## A single trader that defeats the naive test

On day $n$ all previous bits are true and the new bit could still fail. Quote zero until date $N$, then one forever. The [loss example](../Rati/LogicalInduction/CompactLoss.lean) buys one share each day before $N$. On date $N$ it buys $2N+1$ shares. In a world where that bit fails, it earns

$$
N-(2N+1)=-(N+1).
$$

For $N=4$ this gives four prior units of profit, nine new shares, and a loss of five in the failing world. All earlier marks are nonnegative. The strategy is one fixed causal rule. It recognizes the first small discount, then trades a sequence of decreasing thresholds. Every complete path, including the all-zero path, has some finite downside bound and unbounded gains.

Nevertheless, take **any** finite list of tests, proposed profit ceilings and loss thresholds. Let each violation be excused if the trader loses more than its proposed threshold *somewhere* on the same path. Choose $N$ after all tested dates and larger than every threshold. A single loss excuses the entire list. One may even require the loss to occur **after** any preassigned dates for those thresholds.

[`passing_late` and `fails_with_deadlines`](../examples/LogicalCompactness.lean) formalize both sides using the same trader and the same two prices. The construction fails as soon as the trial must supply a loss by a fixed deadline.

## The correct quantifier order

Each coordinate $c$ of an assignment $x$ has a finite menu $M_c$. In an ordinary market the coordinates are pairs of a date and a claim. A test specifies a trader $i$, proposed loss threshold $a$, date $n$ and world $w$. Let $G_i(n,w;x)$ be cumulative profit there. Before considering any finite tests, choose a ceiling $b_i$ for each trader and a possible loss region $L(i,a)$ for each pair of trader and threshold.

The check at a live world is

$$
G_i(n,w;x)\le b_i
\quad\text{or}\quad
\exists(t,v)\in L(i,a),\quad v\text{ live at }t,\quad G_i(t,v;x)<-a .
$$

Inactive worlds impose no requirement. A finite trial chooses any finite set of checks and any finite set of coordinates. There must be a *single* assignment passing all those checks together and meeting the menus at all those coordinates. Different trials can use different assignments.

[`market_samples_iff`](../Rati/LogicalInduction/CompactMarket.lean) proves that a safe market meeting all menus exists exactly when

$$
\exists b,L\ \ \forall\text{ finite trials}\ \ \exists x\text{ passing the trial},
\qquad |L(i,a)|\le 1 .
$$

The loss region can consist of **one specified date and world**, or be empty. It is shared by every test of the same $i,a$. A candidate that meets the requirement for all trials at once cannot be exploited. A genuine lower bound for a trader makes the second disjunct impossible at that threshold, leaving the upper bound. Conversely, on a safe market a trader either has an upper bound or supplies one loss for each proposed lower bound.

### Three versions and their assumptions

| What observations are determined by finitely many coordinates at the given input? | What may be fixed before the trials? |
|---|---|
| Liveness and the mark at each individual date and world | [At most one loss sample](../Rati/LogicalInduction/CompactSamples.lean) per trader and threshold |
| The whole live set and mark function at each date | [One deadline](../Rati/LogicalInduction/CompactDeadlines.lean) per trader and threshold. The loss can be in any live world up to that date. |
| Individual observations, with a loss floor on every permitted assignment | [One profit ceiling](../Rati/LogicalInduction/CompactCeilings.lean) per trader, with no excuses |

In the last row the floor can depend on both trader and assignment. It need not be uniform or computable. In the first row a uniform finite set of reads for all worlds is unnecessary. The ordinary market theorems require locally determined daily orders. These can be discontinuous functions of exact prices, even including future prices for these particular statements.

The [shared-rule version](../Rati/LogicalInduction/CompactLedger.lean) permits different markets, trades and even evidence streams for different tests of one common assignment. The evidence may depend on what is published. The key is finite dependence of the stated observations. Neither the number of traders nor the number of worlds has to be countable.

## Why the proof works

Order trials by adding more tests and more coordinates. Choose a passing assignment for each. An ultrafilter extending the tails of this order settles a value in the finite menu at every coordinate. Any finitely many of the settled values can still be matched simultaneously by a trial passing any finite list of checks. If the assembled assignment failed a check, finite observation would exhibit a finite part of the assignment forcing this failure. The matching trial gives a contradiction.

See [`select` and `simultaneous`](../Rati/LogicalInduction/CompactSelection.lean). The same argument gives [`Reads.uniform`](../Rati/LogicalInduction/CompactReads.lean). On a fixed product of finite menus a locally determined output can be read from one finite set of coordinates uniform over all allowed inputs. These arguments do not give a program for locating the coordinates.

## What else can escape?

* **Price precision.** Allow the first quote to be any unit rational. Its reduced denominator minus one picks one trader from a countable family. That trader exploits, all others are idle. Every finite team can therefore be made idle forever. A fixed finite menu at that one quote immediately gives a finite team that covers every remaining possibility.
* **A read with no finite witness.** Use binary prices and let the first one in the opening row choose the trader. The all-zero row needs an exceptional reader. Every finite team can again be silenced, this time because an unseen one can be moved along the row. Only the exceptional reader needs a nonlocal test.
* **A bound chosen after the trial.** In the [personal-horizon construction](LOGICAL_PERSONAL.md), a single product of finite menus contains a safe deletion market for every omitted reader. Every proper subfamily then has a common profit upper bound, but the bound depends on which reader was omitted. Even a different ceiling for every reader cannot work across all trials.

The first two examples have a common loss floor on unit paths. See [`Price`](../Rati/LogicalInduction/CompactPrice.lean). For the third, [`HandoffTest.Menus.reject`](../Rati/LogicalInduction/CompactHandoff.lean) supplies finitely many trader, date and world triples defeating any proposed ceiling list on every listed market. This is the [finite obstruction theorem](../Rati/LogicalInduction/CompactMarket.lean) applied after fixing the list.

## Rational prices

A unit rational market exists exactly when one can choose, **before all trials**, a denominator bound $h(n,j)$ per cell and use its finite menu together with the ceiling and loss tests. The bound can vary arbitrarily by cell. See [`unit_iff` and `unit_funded_iff`](../Rati/LogicalInduction/CompactRational.lean).

This leaves two harder questions. The [market search results](LOGICAL_MARKET_SEARCH.md) ask how one could select the prices or bounds given a family. The [price menu theorem](LOGICAL_PRICE_MENUS.md) fixes the permitted prices first and asks whether *every* countable family of adaptive continuous-order policies can be accommodated.
