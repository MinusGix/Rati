# What does one follow-up buy?

Estimate the mean absolute deviation of an unknown population on $[-1,1]$,

$$
  A(\mu)=\mathbb E_\mu|X-\mathbb E_\mu X|.
$$

Each person sees only their own noisy record and sends one bit through their own link. Nobody gets asked twice. How many different questions does this job take?

| Survey design | Exact requirement for consistency once every moment is available |
| --- | --- |
| Assign questions before observing the replies | The number of distinct questions must tend to infinity. |
| Ask one group first and then choose a common question for the rest | Two questions suffice on each run. One common question fails. |
| Count every question prepared, even on unused branches | The list size must tend to infinity, even if the researcher can change questions after every reply. |

The two growing budgets can grow arbitrarily slowly. The feedback symbol that chooses the follow-up must itself have a growing number of possible values. Rates of convergence and the complexity of specifying a question are separate issues.

[AdaptiveDeviation](../RatiSLTExamples/AdaptiveDeviation.lean) checks these comparisons on the same panel. It also computes the price of asking one common question and the price of short records.

## Two groups, one bit per person

Use the [fresh panel model](SLT_BATCH_BITS.md). At stage $i$ each of $N_i$ independent people has a trait $x$ drawn from $\mu$. Given $x$, the record comprises $m_i$ independent signs of mean $\tanh(d_i x)$, where $d_i\to0$ through positive values. A question is a table of probabilities of saying yes, one for each possible record. A person's private draw is independent of everyone else's. The researcher sees the outputs of the links.

1. Give the first group one question designed to estimate the mean. Round the estimate to a grid point $z$ and send its index to the second group.
2. Give everyone in the second group the question designed to estimate the average of $|X-z|$. Use that estimate as the answer.

The people never need to know their true traits. For each fixed $z$ the desired average can be approximated by the expectation of a score on one record. Rescale it into a yes probability, send one bit, and undo the rescaling in the estimate. The same construction works for the first group. Rounding and the first group's estimation error contribute at most $|z-\mathbb E X|$ to the error in the second average.

Split the links [in order by total strength](../Rati/Learning/BinarySplit.lean), losing at most one unit from half the total for either group. No extra people or links are needed. At each fixed precision a finite grid suffices. Conditional on the first group's replies, the second group's records are still independent with their original law. The second estimate need only be accurate at the selected grid point. [BinaryFollowup](../Rati/Learning/BinaryFollowup.lean) and [BinaryRounds](../Rati/Learning/BinaryRounds.lean) implement the two groups as a sequential survey. [BatchFollowup](../RatiSLT/BatchFollowup.lean) covers any family of learnable means with the same bound on error from the first estimate.

Write $S_i$ for the sum of the [link strengths](SLT_LINKS.md), $b_i=\min(1,m_i d_i^2)$ and $q_i$ for the number of possible follow-up questions. The exact criterion in [`deviation_followup_iff`](../RatiSLT/DeviationQuestions.lean) is

$$
 q_i\to\infty
 \quad\text{and for every fixed } k\ge1,\quad
 m_i\ge k\text{ eventually},\quad S_i b_i^k\to\infty.
$$

These are the evidence requirements for the **entire population law**. Even unrestricted adaptive surveys need all these orders to estimate $A$. In the [worked design](../RatiSLTExamples/PanelPooling.lean) there are $n(n^n)^2$ people with $n$ actions at $d=1/n$. Marked erasures let one bit in $n^n$ through on average. Then $b=1/n$ and $S=n\,n^n$ suffice for every fixed order.

## Why a single number needs so many averages

Try replacing $\mu$ by another law $\nu$ in every mixture with every background. If $A$ never changes, the two populations must be identical.

To see this, put a tiny proportion $t$ of $\mu$ into a population concentrated at $z$. The [first-order change](../RatiSLT/MeanDeviation.lean) is

$$
 \lim_{t\downarrow0}\frac{A((1-t)\delta_z+t\mu)}t
    =|\mathbb E X-z|+\mathbb E|X-z|.
$$

At $z=-1$ this gives $2(1+\mathbb E X)$. Knowing the mean leaves the entire curve $z\mapsto \mathbb E|X-z|$. Its [right derivative](../RatiSLT/DeviationLaw.lean) is $2\Pr(X\le z)-1$, including the atom at $z$. Thus the substitutions preserving $A$ recover the whole distribution function. A single measurement of $A$ alone does not identify the law.

Equality on any fixed list of averages survives mixing with a common background. A list determining $A$ would therefore have to identify every population. No finite list does. The [dimension theorem](SLT_DIMENSION.md) handles questions changing with sample size and estimation at every fixed population. The same reasoning applies to **any subset of moments**. This proves the matching necessity for fresh records and for [retained records](SLT_RETAINED_PANELS.md).

## What if we charge for the whole list?

For a continuous decision on all populations, at each stage allow a finite nonempty list of questions. Choose the next entry using any of the earlier received answers. The list and the selection rule can change every stage.

In the fresh panel model **pointwise consistency with this feedback is equivalent to uniform consistency with preassignment at the same list sizes**. The survey can be redesigned. The equivalence concerns feasibility in the limit. It makes no assertion of equal risk at finite sample sizes.

* [Every possible transcript](../Rati/Learning/BinaryPrepared.lean) has a probability determined by the list of yes probabilities. Each probability on that list is an affine function of the population. If at most $k$ slots recur infinitely often, [the decision must factor through $k$ averages](../RatiSLT/PopulationPrepared.lean).
* When there is a smallest such $k$, eventually there are at least $k$ slots. Use the finite-dimensional construction. When there is none, the list size tends to infinity. At each precision choose a finite set of available moments, then increase the precision as evidence and list size permit. [Deterministic preassignment](../Rati/Learning/BinaryVariable.lean) suffices in this second case.

[BatchPrepared](../RatiSLT/BatchPrepared.lean) proves the equivalence and the exact test using the available moments. [HistoryPrepared](../RatiSLT/HistoryPrepared.lean) proves the parallel result for nonconstant continuous decisions on populations with nested, continuous action histories. In that setting use identification by the available record laws and divergence of total link strength. A constant answer always works for a constant target.

## Three error calculations

**One common question.** For any continuous score on a connected compact trait space, some single trait has exactly the population's average score. Hence some point mass has precisely the same yes probability as the equal mixture at $-1,1$. The reply laws coincide for any links and any panel size. Both variance and $A$ are zero on every point mass and one on the equal mixture. The constant estimate $1/2$ is minimax, with worst squared error **$1/4$**. [CommonRisk](../RatiSLT/CommonRisk.lean) gives the general result for targets in $[0,1]$ with these extrema.

**All records, one panel.** Suppose the second moment is estimable from raw data and eventually everyone has at most three actions. Write $v$ for variance. [DeviationBounds](../RatiSLT/DeviationBounds.lean) gives

$$
 A^2\le v\le A,\qquad v\le A\le\sqrt v.
$$

The first bound is Cauchy–Schwarz. For the second, write $v=\mathbb E[X(X-\mathbb E X)]$ and use $|X|\le1$. The interval has largest width $1/4$ at $v=1/4$. These laws attain both ends while matching even the third moment.

| Law | First three moments | $A$ |
| --- | --- | ---: |
| Equal weights on $-1/2,1/2$ | $0,1/4,0$ | $1/2$ |
| Weights $1/8,3/4,1/8$ on $-1,0,1$ | $0,1/4,0$ | $1/4$ |

The [minimax limit](SLT_PANEL_MINIMAX.md) is one quarter of the squared width, **$1/64$**. The pair witnesses the moment gap. Their finite-stage record laws need not coincide. With at most one action eventually, the limit is **$1/4$**. [DeviationRisk](../RatiSLT/DeviationRisk.lean) verifies both limits.

**All records, kept over time.** At stage $i$ take $(i+1)^i$ people, two actions each and $d_i=1/(i+1)$. The current panel has the $1/64$ limit above. Keeping the raw panels gives uniform consistency for $A$ and the full law. Here the researcher can compare responses at different known mismatches.

**One bit, kept over time.** On these very same panels ask everyone whether both signs were positive. The [gate archive](SLT_RETAINED_BITS.md) learns $A$ uniformly with this one fixed question. The lower bound on the list of prepared questions concerns the fresh panel or a nested sample of individual histories in the fixed population experiment above.

```sh
lake build RatiSLT.HistoryPrepared RatiSLTExamples.AdaptiveDeviation
```
