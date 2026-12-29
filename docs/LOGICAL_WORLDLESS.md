# Can a logical inductor dispense with worlds?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [B3. Which parts of a logic does the market need?](LOGICAL_INDUCTION_FRONTIERS.md#b3-which-parts-of-a-logic-does-the-market-need) · [Lean examples](../examples/Worldless.lean)

Suppose two claims can each pay zero or one. Quote each at a quarter. On the worlds $00,11$ these prices protect against every schedule. Give $00$ three times the weight of $11$. On $01,10$ buying both earns a certain half every day. The [marginal payoff sets agree](../examples/Worldless.lean), but the sum distinguishes the markets.

The market can dispense with named worlds if it keeps the lower bounds on **every finite portfolio**. Whether these bounds can be explained by ordinary payoff vectors is a separate question.

## What a trader observes

Fix an ordered field $R$, an arbitrary claim type and a price path $P$. At date $n$ let $(q,b)\in C_n$ mean that the finite signed portfolio $q$ pays at least $b$. For explicit worlds this means $b\le v_w(q)$ for every $w$ still plausible at $n$. Upper bounds come from negating $q$.

For a trading schedule $T$ put $H_n=\sum_{i\le n}T_i$ and $a_n=\sum_{i\le n}P_i(T_i)$. Cumulative profit is $v_w(H_n)-a_n$. Thus

| Profit bound at date $n$ | Evidence required |
| --- | --- |
| At least $b$ | $(H_n,b+a_n)\in C_n$ |
| At most $b$ | $(-H_n,-b-a_n)\in C_n$ |

[`exploits_iff` and `transfer_class`](../Rati/LogicalInduction/Worldless.lean) preserve bounded downside, unbounded upside and hence safety for any given class of schedules. A particular trader requires agreement only along its holdings and their negatives. Conversely, testing all lower profit bounds recovers the cuts by buying once at zero prices. This argument needs no boundedness, survival or completeness. It includes empty evidence dates.

## Recovering worlds from bounds

[`cut_representation_iff`](../Rati/LogicalInduction/WorldlessCuts.lean) gives exact conditions for a shrinking, daily nonempty population of worlds that decide all comparisons. The evidence grows by inclusion. At every date it satisfies three rules.

1. **Coherence.** Bounds add and scale by nonnegative amounts. The bounds for zero shares are precisely $b\le 0$.
2. **Closure.** If every $t<b$ is a lower bound for $q$, so is $b$.
3. **Local boundedness.** Every portfolio has some lower bound. Apply this to $-q$ too. For ordinary profiles this is equivalent to bounding each claim separately over the population. Bounds on the first date suffice by monotonicity.

A *cut world* is such a system deciding $(q,b)$ or $(-q,-b)$ for every comparison. To refute a missing bound $(q,b)$, closure gives a missing $(q,t)$ with $t<b$. [Adjoin the opposite bound](../Rati/LogicalInduction/UniversalCut.lean) $(-q,-t)$, extend coherently to decide all comparisons, then close the weak endpoints. The strict gap survives. Taking **all** these extensions therefore recovers exactly the given bounds.

Compactness enters when combining dates. The increasing union is coherent because every finite calculation fits inside one date. [`compact`](../Rati/LogicalInduction/WorldlessCuts.lean) shows that some completed world respects every date and that the shared bounds of all such survivors are precisely the closure of the union.

## When does each claim have a value in the field?

With the least-upper-bound property, each decided direction has a [unique mark](../Rati/LogicalInduction/UniversalMarks.lean). The marks are linear, giving one scalar payoff vector per world. [`representation_iff`](../Rati/LogicalInduction/WorldlessRepresentation.lean) recovers the same evidence with ordinary profiles. Enlarging an existing population to all compatible profiles preserves every exploitation verdict over any field. Over a complete field it also restores a survivor whenever the initial claims are individually bounded and every date is live.

[`representation_iff_complete`](../Rati/LogicalInduction/WorldlessCompleteness.lean) shows why the field assumption matters even for one claim. Demand at least every element of a nonempty bounded set and at most every upper bound. Each finite list allows an interval of values. A scalar world satisfying all demands would give a supremum. Over $\mathbb Q$ take the nonnegative rationals whose square is less than two.

## Safe prices when the cuts are primitive

Now assume the field is Archimedean and allow **all schedules**. [`eventually_valid`](../Rati/LogicalInduction/WorldlessSafety.lean) forces the quoted vector itself to satisfy every known bound on every sufficiently late date. Any violation scales to one sure unit of profit. On decided evidence with the three rules, eventual validity suffices too.

More generally [`depth_of_safe`](../Rati/LogicalInduction/WorldlessDepth.lean) forces a uniform eventual cap on one-day upside at unit risk. Otherwise choose increasingly profitable dates and split a single unit of risk geometrically among them. For fixed prices the cap suffices under local boundedness, since the whole trading history costs exactly the price of its holdings. For static coherent evidence `static_iff` makes existence equivalent to finite depth at some scalar quote, even without a scalar representation.

[`packs_iff`](../Rati/LogicalInduction/WorldlessPacking.lean) removes the winner from the [finite cancellation tests](../Rati/LogicalInduction/UniversalPacking.lean). For a guaranteed floor $b$, take any $t$ that fails to be an upper bound. Demand $b+(t-b)/D$. For some common $D\ge 1$ on a tail, every finite list with cancelling shares must have nonpositive total demand. This characterizes unrestricted market existence over complete fields under the three rules. It also works over the rationals for countably many claims with individually bounded scalar evidence.

## Pricing without an exact representation

Assume only increasing coherent evidence and an Archimedean ordered field. This allows missing endpoints and portfolios without floors. [`safe_iff_controlled`](../Rati/LogicalInduction/WorldlessCapital.lean) gives three necessary and sufficient conditions on a given price path.

* At every date each portfolio with a certified floor has some certified ceiling. A position that can lose arbitrarily much either way needs no bound.
* Eventually one $K$ works at every date. Whenever $(q,P_i(q)-1)\in C_i$, we also have $(-q,-P_i(q)-K)\in C_i$.
* Eventually each price change costs at most $e_i$ times the certified width. For all $(q,b),(-q,-c)\in C_i$ require $|P_{i+1}(q)-P_i(q)|\le e_i(c-b)$. The nonnegative $e_i$ have bounded partial sums.

To prove necessity, choose one position nearly maximizing the overnight gain per unit width at each step. [Rebalancing](../Rati/LogicalInduction/WorldlessMovement.lean) makes all those gains appear on a single account. For sufficiency, the same accounting identity gives an upper bound by induction over any window whose total movement is sufficiently small.

### The residual portfolio

Keep the first condition and suppose the language is countable. Write $F_N$ for the ordinary scalar quotes $p:\Phi\to R$ respecting all evidence at $N$. These quotes can satisfy strictly more bounds than the evidence supplies. Consider the following two tests.

1. **Finite windows.** For some $m,K$, each finite window $[m,N]$ admits one quote satisfying the one-day guarantee $K$ on every date in the window. Different windows may choose different quotes.
2. **Residual shares.** Take the bets above from dates at or after $m$, with one common factor $D\ge1$. Form the sum $Q$ of their shares, which can be nonzero. For any date $N$ and bound $a$, require

$$
\left(\forall p\in F_N,\quad p(Q)\le a\right)
\ \Longrightarrow\
\sum_j \left(b_j+\frac{t_j-b_j}{D}\right)\le a .
$$

[`exists_iff_windows` and `exists_iff_checks`](../Rati/LogicalInduction/WorldlessExistence.lean) prove that **either test characterizes existence** of a safe moving market, with the first condition above on every day. The second test includes cancellation by taking $Q=0$ and $a=0$. The empty list forces $F_N$ to be nonempty. Each test uses finitely many dates, though a single day's evidence can itself contain infinitely many inequalities. This distinction matters for computation.

On a safe path, take the last price in a sufficiently late window. Small total movement transfers its depth bound backwards with arbitrarily little slack. A common price on a window pays all demands and obeys any cap on their residual shares implied at its end. Conversely, [combine all demands with the scalar consequences](../Rati/LogicalInduction/WorldlessEnvelope.lean) at each date. The residual test is exactly what keeps this collection consistent. Approximate one extension of these comparisons on each $F_i$. Although the sets $F_i$ can discard possible outcomes, certified widths still bound the approximation errors. Testing every threshold which fails to be a ceiling then recovers the full one-day guarantee in the original evidence.

[`capital_threshold_iff`](../Rati/LogicalInduction/WorldlessWealth.lean) gives the same sharp comparison as [the scalar theorem](LOGICAL_UNIVERSAL.md#how-much-capital). A net unit-risk profit cap strictly below $B$ is attainable on some tail precisely when a residual test passes with $D-1<B$ on some tail.

### Three rational examples

Use a missing rational cut $\alpha$ for the square root of two. [The Lean examples](../examples/Worldless.lean) distinguish existence of a compatible quote, safety, and exact representation.

| Formal endpoints | Compatible scalar quote | Cancellation | Safe path |
| --- | --- | --- | --- |
| $\alpha$ alone | None | Passes at $D=1$ | None |
| $(0,0),(1,\alpha)$ | The origin works | Passes at $D=2$ | None |
| $(-1,-\alpha),(1,\alpha)$ | The origin works | Passes at $D=2$ | Constant zero |

For [the segment](../Rati/LogicalInduction/WorldlessSegment.lean), a positive first coordinate would realize $\alpha$ as the ratio of the two coordinates. Hence every compatible scalar quote prices the first share at most zero. The evidence gives that share floor zero and permits upside beyond $1/2$. Its demand $1/(2D)$ violates the residual test for every finite $D$. In [the symmetric example](../Rati/LogicalInduction/WorldlessSymmetry.lean) the same ratio obstruction rules out exact representation, but every profit at zero prices is matched by an equal possible loss.
