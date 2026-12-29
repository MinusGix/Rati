# How small a cost imbalance matters?

Keep each person's single demonstration, with known mismatch
$d_i$ for the $N_i$ people arriving at time $i$. The goal is to
[predict the next person's signal](SLT_PREDICTION.md) by $+1$ or
$-1$. The squared error of predicting $+1$ costs $c_n$ times as
much at horizon $n$. Write $R_n(c_n)$ for optimal Bayes regret
relative to knowing the population, maximized over priors. The
prior can depend on the horizon. Put

$$
\delta_n=|c_n-1|,\qquad B_n=\sum_{i<n}N_i d_i^2,\qquad
\tau_n=\frac{1}{\sqrt{1+B_n}}.
$$

For example, let one person arrive at each $i$ with $d_i=1/\sqrt{i+1}$.
As $c_n\to 1$, the [critical rate](../RatiSLTExamples/PredictionCritical.lean) is

$$
R_n(c_n)=\Theta\left(\delta_n+\frac{1}{\sqrt{\log n}}\right).
$$

An imbalance of $1/\log n$ is smaller than the sampling error.
An imbalance of $1/(\log n)^{1/4}$ dominates it. In the second
case the regret divided by the imbalance tends to **one quarter**.
These comparisons concern the risk under a correctly specified
prior, with the worst prior taken at each time.

## Finite sample bounds

Suppose $1/2\le c\le2$. If any estimator of $M_1$ has expected
absolute error at most $e_n$ uniformly over populations, then

$$
\frac{|c-1|+\tau_n}{16}\ \le\ R_n(c)\
\le\ \frac{|c-1|}4+2(1+c)e_n.
$$

* The [noise bound](../RatiSLTExamples/MovingPrediction.lean)
  holds even on populations concentrated at one signal. At a point
  mass the payoff gap has a root in $[-1/2,1/2]$ and grows at least
  twice as fast as the signal. Place two point masses a distance
  $\tau_n$ apart, centered at the root. Both wrong predictions cost
  at least $\tau_n$. The [overlap of the two laws](../RatiSLT/PanelOverlap.lean)
  is at least $e^{-1/4}/2$. This argument extends to longer records
  when $B_n$ counts all actions.
* The separate bound from [hidden spread](../RatiSLTExamples/PredictionFloor.lean)
  uses populations with the very same data law. Its lower bound
  divided by $|c-1|$ tends to $1/4$ at equality.
* The [upper bound](../RatiSLT/GapEstimate.lean) applies to any
  binary decision. The mean locates an interval of width $|c-1|$
  containing the payoff gap. Estimate the location and use the
  best lottery for that interval. Moving the interval adds at most
  the absolute location error to regret.

Consequently the [joint limit](../RatiSLTExamples/PredictionTransition.lean)
is $R_n(c_n)/\delta_n\to 1/4$ whenever $c_n\to1$,
$\delta_n>0$ eventually and $e_n=o(\delta_n)$. The order of
limits in the [fixed-cost calculation](SLT_PREDICTION.md) can
therefore be removed under an explicit precision condition.

## When the direct estimate suffices

For signs $A_{ij}$ of conditional mean $\tanh(d_i x)$, use

$$
\widehat M_1=\frac{\sum_{i<n} d_i \sum_{j=1}^{N_i} A_{ij}}{1+B_n}.
$$

[Independence](../Rati/Learning/ProductError.lean) controls the
variance. The [nonlinear remainder](../RatiSLT/SinglePrecision.lean)
gives uniform expected absolute error at most

$$
\tau_n+\frac{1+\sum_{i<n} N_i d_i^4}{1+B_n}.
$$

If $\sum_i N_i d_i^6<\infty$ then
[Cauchy–Schwarz](../RatiSLT/MeanPrecision.lean) bounds the fourth
power sum by a constant times $\sqrt{B_n}$. This proves
[$R_n(c_n)=\Theta(\delta_n+\tau_n)$](../RatiSLTExamples/PredictionRate.lean)
as $c_n\to1$. The sixth power condition is sufficient for this
estimator. It is not a requirement for consistency.
[Two designs with identical budgets](SLT_EQUAL_BUDGET.md) show
why the noise scale alone cannot determine the rate in general.
[The finite-panel modulus](SLT_PANEL_RATES.md) bounds the best
achievable precision for arbitrary mismatches and record lengths.
For [arbitrary panels and moderate price ratios](SLT_PREDICTION_RATES.md),
the resulting regret rate is determined by the first two moment
moduli with their respective payoff weights.

## Arbitrary record lengths and converging costs

For any schedule and $c_n\to c$ the regret tends to the limiting
worst Bayes regret at $c$. The [stability bound](../RatiSLT/MovingLoss.lean)
uses a uniform loss perturbation of at most $4|c_n-c|$. With
eventually positive mismatches tending to zero and $c>0$, the
limit is zero exactly when the [pooled moments](SLT_RETAINED_PANELS.md)
include the mean and, if $c\ne1$, the second moment. In particular
a cost unequal to one at every finite time can still yield
vanishing regret with just one sign per person.
