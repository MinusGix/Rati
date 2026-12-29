# Which prices must a trader remember?

[Research summary](LOGICAL_THEORY.md) · [Portfolio chains](LOGICAL_CHAINS.md) · [Announcement game](LOGICAL_ANNOUNCEMENTS.md) · [Lean examples](../examples/LogicalPortfolioTrees.lean)

An expression strategy specifies one finite arithmetic expression for each day's orders. It can read today's quotes and the earlier public prices. Suppose we require that on permitted histories, a trader's order can depend only on the current row and a record of **bits** from earlier rows. Which bits suffice?

## When is one bit necessary?

A claim pays zero or one. Both worlds remain live. Each round opens at ¼ or ¾ and closes at ½. The next opening is free to change. A library of questions specifies which observations the trader can retain. A bit is an arithmetic expression taking only the values zero and one at permitted quotes. For example $2p-1/2$ identifies the opening price.

**Exact result.** A funded expression trader can force unbounded gain with this record [if and only if](../Rati/LogicalInduction/CompactRecallCriterion.lean) there are infinitely many rounds where some allowed bit distinguishes the two opening prices. Only one bit from each selected round is used, and on permitted histories it need be kept only until the next close. Remembering every opening up to a fixed cutoff is insufficient. Remembering the openings of square-numbered rounds suffices.

| Opening | Order | Order at ½ | Realized gain in either world |
| --- | --- | --- | --- |
| ¼ | Buy one | Sell one | ¼ |
| ¾ | Sell one | Buy one | ¼ |

The [compiled rule](../Rati/LogicalInduction/CompactRecallRule.lean) uses no discontinuous test. At an opening quote $p$ in an active round the order is $s(2-4p)$, with initial stake $s=1$. At the next quote $r$ set $s'=s\max(0,1-2|r-1/2|)$ and trade $-s'(2-4p)$. Carry $s'$ forward. All permitted closing prices leave $s=1$. Even at forbidden prices the [loss on a closed round](../Rati/LogicalInduction/CompactRecallFunding.lean) is at most $s-s'$, and the open position alone risks at most $s/4$. Thus one unit covers all losses. The record restriction applies on permitted paths. Off the menu, the expression can use past quotes for this safeguard.

### Why forgetting is costly

Take any allowed price history $P$. After the last opening the trader can distinguish, consider three other histories that agree up to then. On subsequent rounds $Q$ flips the opening selected by $P$, $L$ always opens low and $H$ always opens high. The closing prices agree. Write $G(P,w)$ for cumulative profit in world $w$ on $P$.

[The following quantity is constant](../Rati/LogicalInduction/CompactRecallPairs.lean) from then on.

$$
G(P,0)+G(P,1)+G(Q,0)+G(Q,1)+2G(L,0)+2G(H,1).
$$

At a low opening, the order is the same on the two histories currently quoting ¼. The four units of weight on that order give three units to outcome zero and one to outcome one, exactly pricing the claim at ¼. The high opening reverses those weights. At the close the record permits only one order across the four histories, and the two outcomes have equal total weight.

If every history had bounded losses, this conserved sum would bound gains on $P$. If some history has unbounded losses, it already answers that trader. With **no remembered openings** the sum is always zero, so a trader risking at most one on permitted histories has profit [at most seven everywhere](../Rati/LogicalInduction/CompactRecallBound.lean). This argument allows arbitrary order functions obeying the information restriction. The winning direction uses an explicit arithmetic strategy.

## The general portfolio tree

Let $D_i$ be the permitted rational price rows at date $i$. A library $J_i$ can be arbitrarily large. Each [portfolio tree](../Rati/LogicalInduction/CompactAnnouncementBranch.lean) is finite. Begin at date $n$ with cash $c>0$ and the entire menu for that date. There are two moves.

1. **Split.** Use an expressible bit in $J_i$ to divide the current set of rows into its zero and one parts. Provide a continuation on both parts. Empty parts need no further argument.
2. **Purchase.** Buy a solvent book affordable at every row of the current part, with the [finite solvency tests](LOGICAL_CHAINS.md#moving-convex-menus) allowed. Finish if the payoff is strictly above one in some live world. Otherwise carry the new book to the next date and restore that date's full menu.

The tree succeeds if it covers all branches. The witness world can depend on the branch. A chain is the special case without splits.

### When the test is exact

Suppose that on every sufficiently late date, finitely many splits leave pieces whose numerical closures are convex under finite rational mixtures and on which each finite panel of prices can be bounded using solvency tests. This covers separated convex pieces with per-claim price or payoff bounds. The library must actually distinguish the pieces. Intersecting or touching sets need not admit such a split.

Under this hypothesis [the following are equivalent](../Rati/LogicalInduction/CompactAnnouncementBranchCriterion.lean).

* Some permitted market answers each given globally funded static expression trader separately.
* For any countable list of adaptive expression policies, a single permitted market protects the whole list.
* Menus are nonempty and local finite upside holds on every date, and there is one date and one positive stake from which **no** portfolio tree succeeds.

Assuming nonempty menus and local finite upside, the first condition can restrict the challengers to traders using the specified bits. A failure yields **one** such static strategy with one unit of downside on all rational histories. For each gain target there is a common finite deadline and a finite list of possible witness worlds. The date and world witnessing the gain may depend on the price history.

Lean uses a weaker local hypothesis, `Resolves`. For each announced order and positive tolerance the finite split can be chosen afresh. On each remaining part $A$, after screening to $B$, some permitted row $p$ must give the order gain at most that tolerance when revalued at any $r\in B$. The [chain argument](LOGICAL_CHAINS.md#moving-convex-menus) proves this on each convex piece. Following the corresponding replies extracts a tree from an adaptive win with arbitrarily little extra starting cash.

### How the record is compiled

[Clip each bit to the unit interval](../Rati/LogicalInduction/CompactAnnouncementBranchSplit.lean) and interpolate the two continuations. On permitted rows exactly one executes. At every other row the result mixes two funded plans, so it remains funded. A [guard on a purchase](../Rati/LogicalInduction/CompactAnnouncementBranchPurchase.lean) scales all its future orders too. It equals one on permitted rows of that branch. No record of the guard is then needed.

Finally, start a sequence of plans with geometrically decreasing risk budgets. Only finitely many have begun by day $i$. Take the union of the lists of bits they need from day $i$. This gives [one finite list per date](../Rati/LogicalInduction/CompactAnnouncementBranchMemory.lean) fixed before trade begins and sufficient for all future decisions. Neither a constant total storage bound nor an efficient algorithm for finding the record follows.
