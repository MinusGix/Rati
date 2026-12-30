# Which questions may a trader ask before trading?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [The game on a new bit](LOGICAL_SPEED.md) · [Causal precision](LOGICAL_PRECISION.md)

The whole collection of rational equality tests determines a rational number uniquely. Yet letting each trader select **any finite set** of these tests for today's quote is compatible with logical induction. Giving a trader the complete answer vector allows it to defeat every market. Why?

## What can change today?

On date $n$ the trader sees the published price vectors through $n-1$. It also observes something about the discount

$$d=1-P_n(q_n)$$

on a designated claim. The date, past and observation may control the entire list of orders, including which other claims to trade. Given those choices, quantities can still depend on current prices through the continuous rational expressions in `Adaptive.Policy`. The history-dependent choices can be arbitrary functions.

Use decreasing sets $W_n$ of possible worlds, rational payoffs in $[0,1]$ and at least one world in their intersection. Each $q_n$ is eventually certified true, possibly much later than $n$. On the observation date assume it can pay zero or is already known to pay one. Other payoffs on an open date can be fractional. A fresh bit is the case in which zero is possible today and the claim pays one tomorrow.

**Protection** means that for every countable family of these trading rules there exists a single rational market with prices in $[0,1]$ defeating all of them. A rule exploits the market if cumulative profit has a common lower bound over dates and then-possible worlds, and no upper bound on those same pairs. The family is chosen first. This is an existence theorem, with no effective procedure promised for selecting prices.

## Two criteria

Assume the observed claim can still pay zero at arbitrarily late observation dates. All intervals below are rational. Dense means that every nonempty open subinterval contains a discount giving the specified answer.

| Information each day | Exact condition for protection |
| --- | --- |
| [Finite questions](../Rati/LogicalInduction/EffectiveReader.lean) from a family $t_i:\mathbb Q\to\{\mathrm{false},\mathrm{true}\}$ | There is one $0<c\le 1$ such that **every finite selection** has some joint answer dense in $(0,c)$. |
| [One signal](../Rati/LogicalInduction/EffectiveSignal.lean) $s:\mathbb Q\to \sigma$, with any set of possible values | There is one $0<c\le 1$ such that **for every $0<a<c$** some value of $s$ is dense in $(a,c)$. |

These are `Reader.Room` and `Signal.Interior` in `Rati.LogicalInduction.Universal.Effective`. If the condition fails, **one rule** exploits every unit market. Thus even the weaker demand of finding a separate market for each trader gives the same condition. If instead every observation is eventually known on arrival, every language works. Pin the price to one and calculate the answers in advance.

* [`Reader.Unresolved.protects_iff`](../Rati/LogicalInduction/EffectiveReaderFrontier.lean) proves the first equivalence. Its positive direction needs only eventual certification, unit payoffs and a surviving world. [`Reader.known_at`](../Rati/LogicalInduction/EffectiveReaderKnown.lean) allows any prescribed eventually known sequence of payoffs.
* [`Signal.protects_iff`](../Rati/LogicalInduction/EffectiveSignalCriterion.lean) proves the second, including the case of eventually known observations. `Signal.fresh_iff` and `Signal.bits_iff` specialize to next-day settlement.
* For a [finite signal range](../Rati/LogicalInduction/EffectiveSignalExample.lean) one value must recur for arbitrarily small left endpoints. Then a single value works on $(0,c)$. The number of available answers matters even when the signal is primitive recursive.

## Asking until an answer is known

A third model allows the next question to depend on the answers already given. One has to specify **where the procedure must finish**. Write $A$ for a set of binary answer vectors containing every vector $t(d)$ that occurs at a unit discount. A decision is allowed if, at each $v\in A$, finitely many entries of $v$ suffice to fix today's order expressions among all vectors in $A$. This is `Dialogue.Finishes`.

The [procedure theorem](../Rati/LogicalInduction/EffectiveDialogueProtocol.lean) proves that the trader can search a sequence of finite patterns in order, stopping on the first match. The converse also holds. This representation needs every cover of $A$ by finite patterns to have a countable subcover. [`CountableSubcover`](../Rati/LogicalInduction/EffectiveDialogueCover.lean) holds whenever the questions are countable, whenever $A$ is countable, or when $A$ is the entire binary cube. The truthful vectors form a countable set because prices are rational.

Under that same cover hypothesis, [`Dialogue.protects_iff_open`](../Rati/LogicalInduction/EffectiveDialogueCriterion.lean) gives the following criterion for the open case. For some common $0<c\le1$, for each $0<a<c$ there exists a vector $v\in A$ such that **every finite part of $v$ is realized densely on $(a,c)$**. Different finite parts can be witnessed by different discounts. Even if $v$ is truthful it can come from a price outside the interval.

* **All vectors.** For fixed history, [compactness](../Rati/LogicalInduction/EffectiveReaderCoherent.lean) gives one finite set of questions working for every answer vector. `Dialogue.univ_iff` proves equivalence to the finite batch model for every stream. In `Reader.thick_iff_center` a single coherent vector serves all finite batches. Every new Boolean test may itself use a different finite batch without changing safety.
* **Truthful vectors.** Require termination only when the replies describe the same actual unit discount. Now the coherent vector has to occur at a unit discount. This extra condition on the market comes from a weaker termination requirement on the trader.
* **Full vector immediately.** A trader can use any function of the entire vector. The whole vector must recur densely for each interior interval, as in the single-signal criterion.

The [positive proof](../Rati/LogicalInduction/EffectiveDialogue.lean) chooses one permitted vector on which the first $n+1$ procedures all stop. The finite union of the entries they need recurs densely. Only the chosen orders have to be reproduced. For the [converse](../Rati/LogicalInduction/EffectiveDialogueGate.lean), each permitted vector has a finite restriction ruling out an interval. Search the subcover until one such restriction matches, then trade through its gap.

### Removing one question

The [two encodings](../Rati/LogicalInduction/EffectiveDialogueExamples.lean) below identify exactly the same rational discount if the entire answer vector is available. “Safe” refers to protection against any prescribed countable family.

| Questions | Must finish on all vectors | Must finish on truthful vectors | May use entire vector |
| --- | --- | --- | --- |
| $d=i$ for every rational $i$ | Safe | Unsafe | Unsafe |
| $d=i$ for every nonzero rational $i$ | Safe | Safe | Unsafe |

In the first row, enumerate rationals and stop on the first yes. This terminates for every actual quote. In the second, every answer is false at discount zero. A procedure required to stop there must return after seeing only finitely many negative answers. Those same answers recur densely on every interval. The full vector still identifies zero uniquely.

[`Signal.Protects.complete` and `Dialogue.Protects.complete`](../Rati/LogicalInduction/EffectiveSignalComplete.lean) preserve all ten core properties when claims are countable, alongside any countable collection of fixed portfolios over time. In particular this includes all computable schedules on an effectively coded claim type. The same file gives `Reader.protects_iff` including the eventual-knowledge case.

## Test languages

The [Boolean examples](../Rati/LogicalInduction/EffectiveReaderExamples.lean) give exact boundaries. Everything below concerns the discount.

| Language | Result | Reason |
| --- | --- | --- |
| Comparisons against thresholds | Safe iff the positive thresholds are bounded away from zero | Below that bound every answer is fixed. A smaller positive threshold divides any proposed interval into two pieces. |
| Binary digits at selected positions | Safe iff positions are bounded | A sufficiently fine digit has both a zero band and a one band inside any proposed interval. |
| Equality with arbitrary rationals | Safe for finite selections | Avoid finitely many points. |
| Parity of the denominator in lowest terms | Safe | Each answer is dense. |
| Parity of $\lfloor1/\lvert d\rvert\rfloor$ | Unsafe | Alternating constant bands accumulate at zero. |
| Two masked versions of the previous test | Each alone is safe, together unsafe | Both answers of each mask are dense. Their joint answers recover the alternating test. |

The examples separate accuracy, discontinuity and safety. One question can defeat every market. A countably infinite language can be harmless to query finitely. Testing each question separately misses what two concepts can express together.

For an infinite signal consider [`Signal.layers`](../Rati/LogicalInduction/EffectiveSignalExample.lean). Write $d$ in lowest terms, take the integer base-two logarithm of its denominator and unpair that natural number. Let the signal be the larger of the first component and $\lfloor1/\lvert d\rvert\rfloor$. For $0\le a<c$, value $k$ occurs densely on $(a,c)$ **iff** $1/(k+1)\le a$. The proof uses odd numerators on dyadic grids of arbitrarily large exponents with prescribed first component. For each positive left endpoint take a large enough $k$. No fixed answer works down to zero.

## Why gaps yield a trader

Suppose the criterion fails. After $k$ sales seek an interval inside

$$\left(0,\frac{2^{-(k+1)}}{k+1}\right)$$

missing from each answer's set of discounts. The interval may depend on the answer. With finite questions, first choose the failing finite selection. The finitely many possible answers have a positive minimum left endpoint. With one arbitrary signal, failure of the interior criterion already gives a common positive lower bound for the left endpoints.

For the answer actually given, write the gap as $(l,u)$. Sell $k+1$ shares for $d\le l$, buy one for $d\ge u$, and interpolate continuously through the gap. This is a legal order expression conditional on the answer. No truthful observation lands inside its own gap.

* Each sale costs at most $2^{-(k+1)}$ on the ultimately true outcome. With two units initially there is always a unit left to cover a purchase.
* Infinitely many sales create arbitrarily large wealth in worlds in which the current claim pays zero. These worlds need only be possible that day.
* If sales stop, every later purchase gains at least a fixed positive amount on settlement.

The [Boolean trader](../Rati/LogicalInduction/EffectiveReaderGate.lean) and [arbitrary signal trader](../Rati/LogicalInduction/EffectiveSignalGate.lean) implement the same argument. To handle arbitrary proof delays, [select trading dates](../Rati/LogicalInduction/EffectiveReaderFrontier.lean) after the previous selected claim is known. [Changing clocks](../Rati/LogicalInduction/EffectiveReaderClock.lean) preserves exploitation in both directions. On an idle date the same portfolio is valued on a subset of the worlds available when it last changed.

## How to protect a countable family

For finite questions, combine the questions asked by the first $n+1$ traders on date $n$. Select a dense joint answer. This determines each of those traders' order expressions **before** the current vector is chosen. Use a fixed surviving valuation $p$ that pays one on all observed claims. If $P$ is an underlying market, blend it to $X=(1-c)p+cP$. The observed discount is now in $[0,c]$.

The [compiler](../Rati/LogicalInduction/EffectiveReaderCompile.lean) substitutes this affine expression for current prices and substitutes the actual published values for past prices. It supplies ordinary adaptive policies to the existing graded existence theorem. [Perturb the observed price](../Rati/LogicalInduction/EffectiveReaderPublish.lean) to realize the chosen answer, with a radius computed from the finite list of order bounds and Lipschitz constants. Error in day profit is at most $2^{-n}$ per registered trader. Each trader has only finitely many unregistered dates. [Affine comparison and summable errors](../Rati/LogicalInduction/EffectiveReaderTransfer.lean) transfer safety.

### Why an infinite signal needs another argument

An answer dense above $a>0$ might require a huge order of size depending on $a$. Choosing $a$ small enough to cover that order would be circular. The construction separates moving the discount away from zero from rounding to the selected answer.

1. Blend with $p$ using coefficient $c/2$ on $P$. Call the result $X$. Choose a world $v_n$ in which the current claim pays zero. If it is already known, [pin its price](../Rati/LogicalInduction/EffectiveSignalCriterion.lean) and use a later open claim as an auxiliary observation which the compiled policy ignores.
2. Compute [a weight](../Rati/LogicalInduction/EffectiveSignalBudget.lean) $\alpha_n=(c/2)2^{-n}/F_n$ from the past. Here $F_n$ is one plus a bound on the past trading volume of the first $n+1$ rules. The vector $Y_n=\alpha_n v_n+(1-\alpha_n)X_n$ has observed discount in $[\alpha_n,c]$, identifying a dense answer before any current orders are chosen.
3. With the answer fixed, [round inside this interval](../Rati/LogicalInduction/EffectiveSignalPublish.lean) with the same summable error guarantee. The [two substitutions](../Rati/LogicalInduction/EffectiveSignalExistence.lean) are still ordinary policy expressions.

The second move need only bound **how much better** a solvent trader can do. For the same portfolio $T_n$, let $g_Z(w)$ denote day profit at $Z_n$. Then

$$(1-\alpha_n)(g_Y(w)-g_X(w))=-\alpha_n g_Y(v_n).$$

If the published strategy never goes below $-B$, its day loss at $v_n$ is at most $B$ plus previous profit in that world. Multiplying by $\alpha_n$ makes the previous-profit term summable. [`Signal.transfer_of_cost`](../Rati/LogicalInduction/EffectiveSignalTransfer.lean) bounds the positive part of the gain from the move, allowing unbounded order sizes. Any exploit after publication would already have been an exploit of the underlying market.

For questions or feasible ranges that change with the date, the [cost of a missing interval](LOGICAL_SIGNAL_COST.md) depends on which losses can occur together. The same proof schedule can give opposite answers for the same question.
