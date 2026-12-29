# The same budget can give arbitrarily different learning rates

Observe one sign from each new person and retain every record.
The sign has mean $\tanh(d_i x)$ conditional on signal $x$.
Compare two designs for the same [equal-cost prediction problem](SLT_PREDICTION.md).
The risk $R_n$ is worst Bayes regret at horizon $n$. The number
of people in panel $i$ is $N_i$.

## What the budget tells us

For eventually positive mismatches tending to zero, the criterion
for $R_n\to0$ is exactly divergence of the quadratic budget

$$
B_n=\sum_{i<n}N_i d_i^2.
$$

The noise scale $\tau_n=(1+B_n)^{-1/2}$ lower bounds regret up
to a constant and [can give the right rate](SLT_MOVING_COST.md).
But the following is possible.

Choose **any** sequence of desired factors $L_0,L_1,\ldots$.
[The separation theorem](../RatiSLTExamples/EqualBudget.lean)
constructs two infinite designs such that

* both mismatches decrease strictly to zero,
* both cumulative budgets are identical at **every** horizon
  and tend to infinity,
* both regrets tend to zero and the faster design achieves
  $R_n^{\rm fast}=\Theta(\tau_n)$,
* at every $n\ge0$, $R_{n+1}^{\rm slow}>|L_n| R_{n+1}^{\rm fast}$.

Thus even a function supplied with the **entire trajectory** of
the budgets cannot always give the regret rate up to constants
depending on the design. See `no_budget_rate`. The two designs
here use different numbers of people. The factors are indexed
by panel, and panel sizes may grow extremely quickly.

[A second theorem](SLT_MATCHED_PANELS.md) keeps the number of
people identical in every panel and the mismatch within a factor
of two. It matches budgets after each block of two panels.

## Why the last panel can do so little

Fix $d>0$. Compare a point mass at $1/2$ with a population
supported on $0,1$ having mass

$$
p=\frac{1+\tanh^2(d/2)}{2}
$$

on $1$. They [give identical sign laws](../RatiSLT/SingleCollision.lean)
at mismatch $d$, since $p\tanh(d)=\tanh(d/2)$, but their mean
difference is $p-1/2>0$. However many people the next panel
contains, it does nothing to separate this pair.

Suppose there are $P$ earlier people. The total triangular
discrimination is at most $2P$. Mix the populations
[symmetrically toward each other](../Rati/Learning/PanelScaling.lean),
multiplying their mean difference by $1/\sqrt{1+2P}$.
Discrimination then falls by a factor $1+2P$. Thus at that
horizon, the [modulus for the mean](../RatiSLT/LastPanel.lean) obeys

$$
\omega_1\ge \frac{\tanh^2(d/2)}{2\sqrt{1+2P}}.
$$

[PredictionBounds](../RatiSLTExamples/PredictionBounds.lean)
gives $R\ge\omega_1/16$. This argument allows the hard pair
to change with the horizon. It uses the entire history and
bounds even the optimal decision under the worst prior.

## Two ways of spending the same budget

Start with mismatches $d_i=2^{-i}$. [Choose each count](../RatiSLT/GrowingPanels.lean)
larger than the total previous count and large enough that
$\tau_{i+1}$ becomes as small as needed compared with the last
display. This is possible because the lower bound depends only
on previous counts and the current mismatch.

In the other design use $N_i^3$ people at mismatch $d_i/N_i$.
The quadratic budget is unchanged. But the fourth power sum
is now bounded by $\sum_i d_i^4\le2$. The [direct mean estimator](../RatiSLT/DilutedSigns.lean)
has expected absolute error at most $4\tau_n$ and the regret
is at most $16\tau_n$. The comparison follows by choosing the
counts once, recursively, for the prescribed factors.
