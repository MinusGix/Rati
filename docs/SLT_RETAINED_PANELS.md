# Keeping old panels as irrationality vanishes

One new person arrives per period. At period $i$ the mismatch is
$d_i=(i+1)^{-\alpha}$, with $\alpha>0$. Given a person's signal
$x\in[-1,1]$, each action is a sign of mean $\tanh(d_i x)$.
Signals are independent draws from the same unknown population
$\mu$. Actions within a record are independent conditional on its
signal. The learner keeps the actions and knows their mismatches.

| Decision | Actions per person | Exactly when uniformly estimable |
| --- | ---: | --- |
| Mean signal | 1 | $\alpha\le 1/2$ |
| Second moment | 1 | Never |
| Second moment | 2 | $\alpha\le 1/4$ |
| Third moment | 1 | $\alpha\le 1/6$ |
| Moment of positive order $k$ | 2 | $\alpha k\le 1/2$ |

The endpoints count. At $\alpha=1/6$, the information sum for the
third moment is harmonic. With $d_i=1/\log(i+2)$, two actions per new
person suffice for **the whole population law** in the topology of
weak convergence. See [RetainedPanels](../RatiSLTExamples/RetainedPanels.lean).

The [power-law rates](SLT_MOMENT_RATES.md) give the optimal squared
error on both sides of these thresholds and at equality. They also
allow the headcount to increase as the mismatch falls.

For [selecting among actions](SLT_ACTIONS.md), absolute values may be
unlearnable even when every payoff difference that matters is known.
[Asymmetric prediction](SLT_PREDICTION.md) gives sharp thresholds and
the first-order cost of moving away from equal penalties.
[Sampling error](SLT_MOVING_COST.md) determines how large this
imbalance must be to dominate the regret at finite horizons.
[A two-population comparison](SLT_PANEL_RATES.md) bounds the best
possible squared error of any continuous population average.

## What changed?

Repeated observations of the same individual inform us about that
individual's signal. Here every person is new. We learn about the
population by observing the response at a succession of different
mismatches. For example, writing $M_j=\int x^j\,d\mu$, the mean of a
single sign has expansion

$$
\int \tanh(dx)\,d\mu(x)=dM_1-\tfrac13 d^3 M_3+O(d^5).
$$

At one mismatch a large sample tells us this **combination** very
precisely. Different populations can give exactly the same combination.
As we retain more panels, a single rival population has to explain
all the earlier combinations too. The argument accounts for noise in
**all** the observations, including the ones informing us about $M_1$.

For a direct comparison, in [the two-action example](SLT_POPULATION_LISTS.md)
at stage $i$, $(i+1)^i$ people each supply two actions at $d_i=1/(i+1)$.
The [limiting minimax squared error](SLT_PANEL_MINIMAX.md) for $M_3$
from the current panel alone is $1/16$. Keeping the earlier panels
makes the entire law uniformly estimable. With just **one** action in
that example, keeping the earlier panels recovers exactly the continuous
decisions determined by the odd moments.

[Keeping just one bit per person](SLT_RETAINED_BITS.md) matches the raw-data criterion on noiseless links. With exactly two signs per person we can keep the answer to the same question every time, whether both were positive. The more general theorem allows the question to depend on the date and also covers noisy links.

## Arbitrary panel sizes and record lengths

At stage $i$, let $N_i$ be the number of new people and $m_i$ the
number of actions per person. Both can vary arbitrarily, including
zero. The known mismatch $d_i$ tends to zero and is eventually positive.
Panels are independent conditional on $\mu$. Set

$$
w_k=\begin{cases}1&k\text{ odd},\\2&k\text{ even}.\end{cases}
\qquad
I_{ik}=\mathbf 1_{\{m_i\ge w_k\}} N_i\min(1,m_i d_i^2)^k .
$$

A positive order $k$ is **pooled** precisely when $\sum_i I_{ik}=\infty$.
Dropping the cap at one gives the same divergence test, since every
active panel beyond the cap already contributes at least one.

* Two fixed populations can be distinguished with error tending to
  zero exactly when they differ on some pooled moment.
* A continuous metric-valued decision is uniformly estimable exactly
  when equality of all pooled moments forces equality of its answer.
  The same condition characterizes pointwise consistency and the
  existence of separate consistent rules for every countable list.
* For a continuous scalar decision the condition also characterizes
  vanishing integrated squared error of the posterior mean under
  **every fixed prior**. It suffices to check every countably supported
  prior. This conclusion is about a universal quantifier over priors.
  For example a point mass already knows its answer.
* Each moment is estimable exactly when its own order is pooled. The
  entire law is estimable exactly when all positive orders are pooled.

The [fresh-panel criterion](SLT_BATCH_MOMENTS.md) needs at least $k$
actions per person eventually and $N_i\min(1,m_i d_i^2)^k\to\infty$ to
learn $M_k$. The [fresh countable-prior condition](SLT_PANEL_POSTERIOR.md)
also suffices for every prior after retaining observations. Cumulative
information can diverge even when the contribution of each panel tends
to zero.

For [one fixed prior](SLT_POOLED_PRIOR.md), apply the criterion on a
single set of prior probability one. The distinction matters even
when two independent draws are almost surely distinguishable.

## Why one rule can work for all populations

1. [Score each panel](../RatiSLT/PooledScores.lean) by a normalized
   product of block averages. Use order $k$ for long records and
   $w_k$ for shorter records of sufficient length. The variances are
   uniformly bounded over sizes, mismatches and populations.
2. For a fixed pair differing on $M_k$, the squared gap of score means
   eventually dominates $cI_{ik}$, with $c>0$ depending on the pair.
   [Reflection](../RatiSLT/ParityContrast.lean) isolates the odd or even
   component. An earlier discrepancy of the relevant parity can only
   improve the order of the gap.
3. The [affine estimation theorem](../Rati/Learning/AffineEstimation.lean)
   uses compactness to make cumulative separation uniform for pairs
   with answers at least $2\varepsilon$ apart. For each prefix the set
   of feasible (mean vector, answer) pairs is convex. A
   [separating hyperplane](../Rati/Math/AffineWeights.lean) gives a
   common affine report with bias below $\varepsilon$ and squared
   weights summing to at most $\varepsilon^2$. Independence converts
   this into risk at most $(1+C)\varepsilon^2$ for score variances
   bounded by $C$. This is an existence proof. It does not give a
   numerical algorithm for the weights or a uniform convergence rate.
4. Conversely, when every pooled moment agrees, [total negative log
   affinity is finite](../RatiSLT/PooledSeparation.lean). For records
   of length one use the first differing odd order. For longer records
   use the first differing order. [Independence](../Rati/Learning/AccumulatedExperiments.lean)
   multiplies affinities, so the overlap stays bounded away from zero.

See the [moment estimator](../RatiSLT/PooledEstimation.lean),
[definitions](../RatiSLT/PooledOrders.lean), [decision
criterion](../RatiSLT/PooledCriterion.lean) and [posterior
theorems](../RatiSLT/PooledPosterior.lean).
