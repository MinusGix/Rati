# What can a trader test?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Finite witnesses](LOGICAL_COMPACTNESS.md) · [Market selection](LOGICAL_MARKET_SEARCH.md) · [Worked tapes](../examples/LogicalTraderClasses.lean)

Give one trader the task of detecting infinitely many mistakes about a fixed subject. Now ask for a single trader that detects infinitely many mistakes **on any one of countably many subjects**. Mistakes scattered across ever more subjects are allowed. Can one trader do it?

**No finite team can do it.** The impossibility still holds if the substitutes can lose arbitrarily much, inspect future prices and choose which finite part of the path to read at each input. Countably many causal traders with a one-unit loss limit can do it. The distinction comes from the quantifiers in the definition of exploitation.

## A classification on one fixed stream

On date $n$ all earlier claims have been verified true, while the current and later claims are unconstrained bits. Write a binary sequence $u$ as the rational market $P_n(j)=u_n$ for all $j$. Conversely extract a tape from any rational market by $u_n=[P_n(n)=1]$. [`tape_quote`](../Rati/LogicalInduction/CompactProfilePrices.lean) recovers the original sequence on the displayed paths.

A set of tapes is **closed** when every exclusion is witnessed by a finite prefix. Write $F_\sigma$ for a countable union of closed sets and $\Pi^0_3$ for a countable intersection of $F_\sigma$ sets. A trader is *local* when at each input its order on each date is determined by a finite set of price cells. The set can depend on the input. A funded trader in our constructions has profit at least $-1$ at every live mark on every rational path.

The table gives the **exact classes of safe tapes**. Here $B,C,B_i,C_i$ range over $F_\sigma$ sets.

| Allowed testers | Safety condition | Lean |
|---|---|---|
| One funded trader | $B$ | [`funded_iff`](../Rati/LogicalInduction/CompactProfileRealization.lean) |
| Any positive finite number of funded traders | Still $F_\sigma$ | [`finite_funded`](../Rati/LogicalInduction/CompactProfileHierarchy.lean) |
| One trader with no funding restriction | $C\Rightarrow B$ | [`single_iff`](../Rati/LogicalInduction/CompactProfileSingle.lean) |
| $n$ traders with no funding restriction | $\bigwedge_{i<n}(C_i\Rightarrow B_i)$ | [`Team`](../Rati/LogicalInduction/CompactProfileTeam.lean) |
| Countably many, even when funded | Exactly $\Pi^0_3$ | [`countable_iff`](../Rati/LogicalInduction/CompactProfileRealization.lean) |

The upper bounds work for general locally determined live marks over an ordered Archimedean field. To witness a common upper bound, guess a natural number. For each fixed guess, one violation is visible after finitely many observations. The set of paths where the guess works is closed, even when there are uncountably many worlds. Existence of some bound is therefore $F_\sigma$. Apply the same argument to negative profit.

For one trader, let $C$ say that some lower bound exists and $B$ say that some upper bound exists. Exploitation is $C\wedge\neg B$. Safety is the implication $C\Rightarrow B$. A path on which losses are unbounded is safe by this definition. This is the source of the extra expressive power. See [`passes_iff`](../Rati/LogicalInduction/CompactProfileUpper.lean).

## Realizing the bounds

Start with $B=\bigcup_i F_i$ for closed $F_i$. [Try one candidate at a time](../Rati/LogicalInduction/CompactProfileSearch.lean). When the previous bits rule out the current candidate, activate a trade and advance to the next candidate. A true candidate can never be ruled out. Every false candidate eventually is. Thus activations eventually stop exactly on $B$.

The [trading rule](../Rati/LogicalInduction/CompactPulse.lean) counts its earlier sales. With $k$ sales, on an active date sell $(k+1)/2$ shares when the discount $1-P_n(n)$ is at most $2^{-(k+1)}/(k+1)$. Otherwise buy half a share.

* A sale spends at most $2^{-(k+2)}$ when the claim settles. Its possible profit on a failure grows with the sale count.
* Purchases risk at most $1/2$ on the open day. If sales stop, every subsequent activation purchases at a fixed positive minimum discount.
* Earlier claims are already settled. The geometric sale budget and the one outstanding purchase give a total one-unit loss limit. Infinite activity supplies unbounded gains, and finite activity gives bounded marks.

To realize $C\Rightarrow B$, use a second activation schedule. When it fires, [override the usual trade](../Rati/LogicalInduction/CompactProfileDownside.lean) with a position of magnitude $2(|\mathrm{cash}|+n+1)$, taking the side that risks at least half the magnitude. If overrides continue, no loss bound is possible. If they stop, a finite prefix cannot change exploitation by the ordinary rule. Choose the second schedule to stop exactly on $C$.

## Why each finite team size matters

Let $D_i=B_i\cap C_i$. All implications hold exactly when the number of true $C_i$ equals the number of true $D_i$. Tests asserting that at least $k$ of finitely many $F_\sigma$ conditions hold are again $F_\sigma$. Counting therefore expresses the **negation** of an $n$-trader condition by at most $n+1$ traders.

The bound is sharp. A [diagonal argument](../Rati/LogicalInduction/CompactProfileHierarchy.lean) encodes the tests of a proposed team and asks that team to answer the opposite question on its own code. A concrete strict example is [`PairRows (n+1)`](../Rati/LogicalInduction/CompactProfilePairs.lean). For each of $n+1$ pairs of rows, if the second row has finitely many ones, then the first must too. This needs all $n+1$ traders. Already one trader with unbounded possible losses can express a condition that no finite set of funded traders expresses.

## The countable step

Arrange the tape in rows by putting bit $\operatorname{pair}(i,j)$ in row $i$, column $j$. Test

$$
\forall i\ \exists N\ \forall j\ge N,\qquad u_{\operatorname{pair}(i,j)}=0.
$$

On the day after a one, activate only the account belonging to that row. A tape with one event per row passes despite arbitrarily late activity. A tape with infinitely many events on one row fails. [`joint_rows`](../Rati/LogicalInduction/CompactProfileRows.lean) proves this on the tape extracted from **every rational market**.

Every $\Pi^0_3$ condition [reduces to this row test](../Rati/LogicalInduction/CompactProfileReduction.lean) using only strictly earlier bits. A [self-application construction](../Rati/LogicalInduction/CompactProfileDiagonal.lean) shows that the complement of the row test is outside $\Pi^0_3$. The complement of a finite team's safety set is always in $\Pi^0_3$. Thus even agreement on just the binary price paths is impossible. The same obstruction reappears in [compression of score families](LOGICAL_SCORE_BASIS.md).

## What requires computation

There are three separate realization claims.

1. **Locally determined orders.** The classification for the tape extracted from every rational path permits exact price tests. Even the causal realization may require noncomputable information about the closed sets in the search.
2. **Continuous expression sequences.** On the binary paths the classification holds inside the actual expression language. [Finite interpolation](../Rati/LogicalInduction/CompactProfileSyntax.lean) reproduces the orders on every Boolean prefix. A [geometric reserve](../Rati/LogicalInduction/CompactProfileReserve.lean) limits losses on other rational paths while leaving the intended funded binary orders unchanged. [`Syntax.countable_iff`](../Rati/LogicalInduction/CompactProfileCode.lean) and its finite analogues assert exact representation on the binary paths. They make no assertion about the tape on the other paths.
3. **Programs.** The row testers and an explicit diagonal detector have [primitive recursive order implementations](../Rati/LogicalInduction/CompactProfilePrefix.lean). The [detector](../Rati/LogicalInduction/CompactProfileDetector.lean) exploits every computable diagonal despite primitive recursive markets that are silent through each requested horizon. See [computable search](LOGICAL_COMPUTABLE_SEARCH.md) for the difference between verifying a path and finding one.

The counting results classify the safe set of a **given** price path. Existentially quantifying over possible prices gives a different hierarchy, described in [market selection](LOGICAL_MARKET_SEARCH.md).
