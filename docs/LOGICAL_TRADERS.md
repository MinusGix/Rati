# When can a program find an exploit?

The [unrestricted test](LOGICAL_UNIVERSAL.md) can pick a different order on each date with full hindsight. How much of that power does it actually need?

**If prices are computable rationals and consistency of finite Boolean assignments is decidable, a date-only program can witness any failure of unrestricted safety.** No enumeration of complete worlds is required. When only inconsistent assignments can be enumerated we can still locate exactly what might escape the programs.

Compare [which tests a trader class can express](LOGICAL_TRADER_CLASSES.md) with [what it takes to compute a safe market](LOGICAL_COMPUTABLE_SEARCH.md).

## What the trader gets

A [schedule](../Rati/LogicalInduction/EffectiveTrader.lean) is a total computable function from dates to finite lists of rational orders on a language with primitive recursive coding. Repeated orders add. There is no running-time bound. Fix the evidence and the price path first. The code can incorporate an algorithm for those prices. This theorem neither constructs one trader against all markets nor guarantees polynomial time.

A schedule exploits a market if its cumulative profit has a uniform lower bound over all dates and worlds then possible, but no upper bound. The upside may occur in different worlds at different times. This makes two [recognition tests](../Rati/LogicalInduction/EffectiveTraderValue.lean) relevant. Given a date, portfolio $q$ and rational number $b$, ask for a procedure that halts exactly in the indicated case.

| Test | Successful case | Boolean equivalent |
| --- | --- | --- |
| `Floors` | Some $d>b$ bounds the payoff of $q$ from below in **every** surviving world. | Impossible finite assignments can be enumerated. |
| `Winners` | Some surviving world pays **more** than $b$ on $q$. | Possible finite assignments can be enumerated. |

The first test requires uniform slack. Strict inequality in each world need not supply it. For a Boolean assignment buy the true entries and sell the false entries. Every mismatch costs one. The top value detects a realization and a strict floor on the opposite order detects impossibility. Conversely, a finite order has only finitely many candidate patterns. [`tests_iff_boolean`](../Rati/LogicalInduction/EffectiveTraderBoolean.lean) proves both directions, including empty evidence dates. A [computable finite table of projections](../Rati/LogicalInduction/EffectiveTraderProjection.lean) also suffices for non-Boolean payoffs.

With both tests and computable prices, [`Effective.all_iff` and `path_iff`](../Rati/LogicalInduction/EffectiveTraderBridge.lean) identify protection against any class containing the schedules with unrestricted safety. The same three conditions apply to the path, namely finite local upside, eventual depth and finite variation.

## Finding a trade

If one fixed holding has bounded loss and unbounded profit on a single date, a program can carry that finite order in its code. Otherwise a failure of safety supplies profitable finite blocks arbitrarily late.

At step $i$ search all [finite blocks](../Rati/LogicalInduction/EffectiveTraderBlock.lean) starting after the preceding block. Require a strict margin above $-2^{-i-1}$ through every prefix and a possible profit above $i+1$ at the last date. Compute each prefix cost and apply the two tests to the accumulated shares. Run all candidate searches in parallel until one passes. These blocks put less than one unit at risk in any finite history and have unbounded possible profit. To issue orders on date $n$ at most $n+1$ successful searches are needed.

The more general [`Searchable.iff_menu`](../Rati/LogicalInduction/EffectiveTraderCriterion.lean) needs only recognition of the successful blocks. Daily order menus may be nonconvex. They must contain zero and admit scaling toward zero by rational factors in $[0,1]$. This keeps the search within the permitted class.

## What if only losses can be certified?

Assume prices are computable and safe against the computable schedules. Assume `Floors`. Guaranteed gains can be tested without `Winners`. [Searching for those gains](../Rati/LogicalInduction/EffectiveTraderGuarantee.lean) already forces [eventual respect for all payoff bounds and finite variation](../Rati/LogicalInduction/EffectiveTraderVariation.lean). Only depth can still fail.

A single [computable sweep](../Rati/LogicalInduction/EffectiveTraderSweep.lean) tries holdings with certified downside when their prices become cheap enough. It bounds losses by two and needs no test of possible upside. Combining its guarantee with the variation bound gives a sharper conclusion.

[`Floors.gap_iff`](../Rati/LogicalInduction/EffectiveTraderPersistent.lean) says unrestricted safety fails **exactly when** for every $\delta,\varepsilon>0$ there are arbitrarily late dates $i$ and portfolios $q$ satisfying all three conditions.

1. Buying $q$ risks at most $\delta$ in every world at $i$.
2. Its payoff range at $i$ is bounded by one and exceeds $1/2$.
3. At some $n\ge i$ the **same holding** has payoff range at most $\varepsilon$.

A uniform limit on how much ranges can shrink on a tail therefore restores the equivalence. In particular, fixed evidence suffices even with moving prices. If prices are fixed as well, [`static_test`](../Rati/LogicalInduction/EffectiveTraderStatic.lean) gives a single primitive recursive trader for that market. Cycle through certified holdings, trading the difference from the previous one. Each holding risking at most one appears at half size, which supplies the slack for recognition.

## Three separations

Each of the following markets passes every computable schedule and fails the unrestricted test. The [barrier](../Rati/LogicalInduction/EffectiveBarrier.lean) used in the constructions is a strictly increasing function $g$ that eventually exceeds every total computable function. A primitive recursive sequence of lower approximations stabilizes at each index. One can recognize $x<g(n)$ but cannot recognize its complement.

**A winner can disappear before a program can find it.** Prices are zero. A world pays zero everywhere or one on a single claim $j\ge g(n)$ on date $n$. A program's entire list of names reached through day $n$ eventually lies below the cutoff. A trader knowing $g$ buys $n$ units of claim $g(n)$ at no risk. [`Frontier.safe_iff`](../Rati/LogicalInduction/EffectiveTraderFrontierTests.lean) proves the exact threshold for any nondecreasing cutoff. A computable function that reaches it infinitely often already suffices to exploit. Here only impossible finite assignments are enumerable.

**A winner can be easy to find and its risk hard to bound.** In the [Boolean copies market](../Rati/LogicalInduction/EffectiveTraderCopiesModel.lean) every price is $1/2$, evidence is fixed and payoffs are primitive recursive. A group of $k+2$ claims can flip together away from a common background. The possibility of the opposite flip depends on a finite simulation. [`Copies.separation`](../Rati/LogicalInduction/EffectiveTraderSeparations.lean) gives enumerable realizations and nonenumerable exclusions. In a [simpler signed example](../examples/LogicalEffective.lean) a program can exhibit gains above any target, yet every computable choice of tickets suffers arbitrarily large losses. Choosing the barrier itself risks only one unit.

**The missing information can be in the prices.** In the [moving half-unit example](../Rati/LogicalInduction/EffectiveTraderPulse.lean) each fixed world pays a signed unit at just one coordinate. On date $n$ the only nonzero price is $1/2$ at $g(n)$. Finite payoff projections are computable. The depth bound is three. Selling the active quote every day gives at least $(n+1)/2-1$ in every world. [`Pulse.safe_iff`](../Rati/LogicalInduction/EffectiveTraderPulseCriterion.lean) proves the exact threshold for strictly increasing $g$. Even a program that could locate the active quote infinitely often by an upper bound alone would suffice.

These examples concern the orders a program can produce given the date. The [fresh-claim problem](LOGICAL_SPEED.md) asks what changes if we supply the past or part of the current price.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Unrestricted traders](LOGICAL_UNIVERSAL.md) · [Computable learners](LOGICAL_EFFECTIVE.md) · [Questions before trading](LOGICAL_SIGNALS.md)
