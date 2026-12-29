# Which learning losses certify safety?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Online pricing](LOGICAL_BRANCHING.md) · [Price aggregation](LOGICAL_AGGREGATION.md) · [Rational examples](../examples/BranchSupervision.lean)

On a fixed history a sequence of prices gets every binary decision right, keeps ample room on both sides of its price, and makes arbitrarily little total squared error even after dividing errors by remaining uncertainty. **A trader can still exploit it.** The problem is that a small, repeatable change can be valuable on every date.

Work over an Archimedean ordered field. There are two exact losses in the [binary evidence model](LOGICAL_BRANCHING.md#one-claim-four-questions). One compares today's quote to a future target. The other scores it as soon as tomorrow's quote is available. They need very different amounts of feedback.

[Weighted losses](LOGICAL_SCORE_BASIS.md) ask when one list of training objectives can be replaced by a smaller list or a single mixture.

## A loss available at the next quote

On date $i$ the public interval has midpoint $c_i$ and radius $r_i=\tfrac12 4^{-i}$. Each new bit moves the midpoint by $r_i/2$ to the left or right and divides the radius by four. The quote $p_i$ precedes bit $i$. Define

$$
L_i=\frac{|p_{i+1}-p_i|}{2r_i}+|p_i-c_i|.
$$

[`next_quote_iff`](../Rati/LogicalInduction/BranchWeights.lean) proves that a path is safe against **all** trading schedules exactly when $\sum_{i<n}L_i$ stays bounded over all horizons $n$. The first term uses the interval **before** the update. The second term is in ordinary price units. No terminal truth value or future interval is needed to compute the score.

* The public midpoint itself has zero label error and a revision cost of $1/4$ every night. It is unsafe.
* A constant price of two never changes. It remains outside the possible range. It is unsafe too.
* If the learner always outputs a price in the interval after some finite date, [revision cost alone](../Rati/LogicalInduction/BranchUpdates.lean) is exact. Merely coming arbitrarily close to the midpoint in ordinary units on arbitrarily late dates also suffices alongside finite revision cost.

[More generally](../Rati/LogicalInduction/UniversalIntervalUpdates.lean), on nested intervals whose spreads vanish, check persistence, eventual interval membership and bounded total normalized revisions. If the interval ever becomes a singleton, feasibility eventually forces its exact price and all subsequent revisions vanish.

### Which weights work?

Multiply the midpoint term by $w_i\ge0$. For **any fixed history** the resulting loss works for every price path [if and only if](../Rati/LogicalInduction/BranchWeights.lean)

$$
\sup_n\sum_{i<n}w_i=\infty,
\qquad
\sup_n\sum_{i<n}w_i r_i<\infty.
$$

These statements mean unbounded or bounded finite sums. They require no infinite sum to exist in the quote field. The first condition excludes the wrong constant. The second protects a safe target whose distance to the public midpoint is at least a quarter radius. Unit weight on any infinite set of dates works. Weighting by the radius fails the first condition. Weighting by its reciprocal fails the second.

## A loss with a delayed label

For a nonnegative integer wait $a_i$, use the midpoint $c_{i+a_i}$ when grading the old quote $p_i$. Measure

$$
E_i=\frac{|p_i-c_{i+a_i}|}{2r_i}.
$$

[`label_iff` and `loss_iff`](../Rati/LogicalInduction/BranchPreviewLoss.lean) give a sharp criterion. The boundedness of the partial sums of $E_i$ characterizes safety on every price path precisely when

$$
\sup_n\sum_{i<n}4^{-a_i}<\infty.
$$

In particular, the simple [reference target](../Rati/LogicalInduction/BranchTarget.lean) $c_{2i+1}$ always works. It is a field-valued label even when no point in the price field survives all the intervals. For a fixed history, any two safe price paths have finite total relative difference, by [uniform contraction](LOGICAL_STABILITY.md#when-does-the-whole-sum-stay-bounded).

A tailored label cannot improve the wait for a guarantee on **all** histories. [`supervision_iff`](../Rati/LogicalInduction/BranchPreview.lean) says a label rule with this guarantee **exists** exactly under the same sum condition. The rule reads at most the first $i+a_i$ bits. Its guarantee must hold for all histories and all proposed prices. Applying the equivalence to the label rule's own output forces that rule to be safe. The same condition characterizes whether one price rule with this much advance information can be safe everywhere.

For the lower bound, many labels can use the same prefix of length $t$. Choose the latest date $i$ with $i+a_i=t$. Set bit $t$ to contradict that estimate's midpoint comparison at maturity. The [total weight of the group](../Rati/LogicalInduction/BranchMaturity.lean) is at most $4/3$ of the selected weight. This produces one adverse history even if the deadlines arrive out of order. Seeing a bit before trading and using it later to score a trade are different operations. The theorem accounts for them separately.

### A sharp logarithmic deadline

Take integer $b\ge2$ and $a_i=\lfloor\log_b(i+1)\rfloor$. A block with the same logarithm $k$ contains $(b-1)b^k$ predictions. Its contribution is $(b-1)(b/4)^k$.

| Wait | Works exactly when |
| --- | --- |
| $\lfloor\log_b(i+1)\rfloor$ | $b<4$ |
| $d\lfloor\log_b(i+1)\rfloor$ | $b<4^d$ |
| $k+\lfloor\log_b(k+1)\rfloor$ with $k=\lfloor\log_4(i+1)\rfloor$ | $b<4$ |

At the critical base four, a constant extra wait multiplies every block cost by the same positive constant. The [block reduction](../Rati/LogicalInduction/BranchLog.lean) shows exactly how much growing correction is necessary.

This deadline applies to a **single target per day scored by relative absolute error**. The next-quote loss uses a different signal, the learner's own revisions, and escapes that restriction.

## Why squared error and correct decisions fail

Using bit $i$ and the later midpoint on that history, move the reference price $c_{2i+1}$ inward by $2r_i u_i$ where

$$
u_i=\frac{\min(\eta/2,\,1/16)}{i+1},\qquad \eta>0.
$$

The [surrogate counterexample](../Rati/LogicalInduction/BranchSurrogate.lean) proves the right midpoint decision on every bit, one-day net depth seven, and simultaneous bounds of $\eta$ on total ordinary absolute error and total squared relative error. The relative absolute error is $u_i$ and the harmonic sum is unbounded. Thus the market is exploitable. This already happens over $\mathbb Q$ on the all-false sequence. The construction is pathwise and uses future evidence. It gives no online predictor of arbitrary bit sequences.

There is no contradiction with a theorem constructing safe quotes from a predictor that makes finitely many mistakes. That theorem specifies **how to price from the predicted bits**. An arbitrary sequence of prices with the same individual decisions can trade very differently.

## What can be read one claim at a time?

The interval calculations come from a more general result for arbitrary live streams. Require a [uniform bound](LOGICAL_UNIVERSAL.md#three-tests-for-a-given-path) on the sum of **absolute** overnight changes on a tail. Each night's position may be any portfolio of spread at most one. A position of zero spread can be scaled arbitrarily, so its quote must stay fixed overnight. Also check local upside on every date. Under these conditions several different kinds of feedback are possible.

| Evidence and feedback | Additional test equivalent to safety |
| --- | --- |
| No resolution hypothesis | On some tail, for a common factor $D\ge1$, honor each [dated ticket](../Rati/LogicalInduction/UniversalHonor.lean) to any requested absolute accuracy on some live date at or after its issue. |
| [Persistence](LOGICAL_RESOLUTION.md#how-to-test-two-dates) | For each fixed portfolio and floor, [check the one-day inequality](../Rati/LogicalInduction/UniversalFixedTests.lean) at arbitrarily late dates with a common factor $D\ge1$. Different checks can use different dates. |
| Persistence and resolution | [Respect every floor](../Rati/LogicalInduction/UniversalObservation.lean) on a tail, or just [check each certified floor separately](../Rati/LogicalInduction/UniversalFloors.lean) at arbitrarily late dates to arbitrary absolute accuracy. |
| Persistence and increasingly accurate scalar labels | For each individual claim, come arbitrarily close to [its current label](../Rati/LogicalInduction/UniversalLabels.lean) at arbitrarily late dates. |

For the last row, a label for $x$ on date $i$ must approach the payoff of $x$ **uniformly over the worlds still possible on date $i$**. The required date can depend on the claim and accuracy. The whole vector of labels need never be a consistent price vector.

There is also [a weighted version](../Rati/LogicalInduction/UniversalWeights.lean). Each claim has its own nonnegative schedule $w_{x,i}$ of unbounded total weight. When the weight is positive, the label $T_{i,x}$ has certified absolute error at most $e_{x,i}$, with $\sum_i w_{x,i}e_{x,i}$ bounded. The additional test becomes bounded total weighted absolute loss $\sum_i w_{x,i}|p_i(x)-T_{i,x}|$ separately for each $x$. There is no uniform loss bound over claims. The overnight test still ranges over portfolios.

The key estimate uses an old ticket whose floor is $b$ and whose upside is known on date $i$. If all such tickets are eventually paid at factor $D>0$ and the remaining variation budget is $V$ with $DV<1$, [the current quote already has gross depth at most $D/(1-DV)$](../Rati/LogicalInduction/UniversalHonor.lean). There is too little future movement to make up a larger shortfall.

## Two learning rules with different guarantees

**Select a price expert.** For a countable list of online price rules enumerate pairs of an expert index $j$ and a natural-number budget $b$ using `Nat.unpair`. Stay on a pair while that expert's full observed next-quote loss is at most $b$. The check includes the prefix **before** the expert was selected. On failure advance one pair. Each test uses only available quotes and evidence.

[`Selection`](../Rati/LogicalInduction/BranchSelection.lean) proves that any passing pair bounds the number of rejections by `Nat.pair j b`. The selected index eventually stops changing precisely when some expert is safe on the realized path. It stops at the first pair that passes every prefix. Initial switches cost only a finite amount. The theorem neither bounds when the last switch occurs nor gives a common wealth bound over different paths. An executable list implementation still needs evaluable experts and comparisons.

**Learn a bit predictor.** With finitely many online predictors, start with nonnegative rational weights $\pi_j$. Vote by weight, breaking ties to the right. Halve the weight of each mistaken predictor. If the vote has made $M$ errors and expert $j$ has made $d_j$, [the potential calculation](../Rati/LogicalInduction/BranchExpertsMajority.lean) gives

$$
\pi_j 2^{-d_j}\le (3/4)^M\sum_\ell\pi_\ell .
$$

For prior share at least $2^{-b}$ this implies $M\le\lfloor5(b+d_j)/2\rfloor$. [Compiling the vote into a price](../Rati/LogicalInduction/BranchExperts.lean) gives the following gross cap at every horizon, with $k$ controlling the simulated continuation length. This caps wealth for schedules whose cumulative net profit stays at least $-1$ in every live world through that horizon.

$$
6(1+4^{-k})5^{\lfloor5(b+d_j)/2\rfloor}.
$$

The comparator may change with the horizon. The [capital-weighted pool](LOGICAL_AGGREGATION.md) competes directly against price rules and gives a sharper prior dependence for that task. All three results specify a rule and a mathematical guarantee. They do not assume successful optimization of a parametric model.

## Selecting a safe expert on general evidence

A version of selection works for arbitrary shrinking evidence and payoff maps over an Archimedean ordered field. Give the learner access to the evidence sets through today. Every expert must itself use only this information. Enumerate triples consisting of an expert, a proposed start date and an integer cap on net profit.

Check each candidate against all horizons seen so far, including the expert's prices before it was selected. Test traders that do nothing before the proposed start and risk at most one unit through the horizon. Advance one candidate on a failed check. A safe expert gives a triple that can never be rejected. [`Selection.stabilizes_iff`](../Rati/LogicalInduction/UniversalSelection.lean) shows under finite local upside that the index settles exactly when some expert is safe on the actual history. When this happens the learner is safe too.

This gives [`Learnable.iUnion` and `countable_iff`](../Rati/LogicalInduction/UniversalSelection.lean). A countable union of learnable families is learnable. For a countable collection of evidence streams **individual existence suffices**. One can use an expert that ignores the evidence and posts its chosen path for each candidate stream. The selector is causal, but testing all portfolios and all possible worlds on a finite history can be noncomputable. The theorem gives no common capital cap or deadline for the last rejection.

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Branching evidence](LOGICAL_BRANCHING.md) · [Quantitative pooling](LOGICAL_AGGREGATION.md)
