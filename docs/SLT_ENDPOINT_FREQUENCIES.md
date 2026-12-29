# When almost all past reports agree with a moving estimate

A demonstrator makes binary choices with a discount mismatch
$d_i=(i+1)^{-1/2}$ and true signal $u=1$. The learner models this
signal as reward times an unknown amplitude. With a uniform reward
on $[-1,1]$, every record leaves the posterior mean reward at zero.

Take an arbitrarily small [change to the sign probabilities](SLT_ENDPOINTS.md)
near the two endpoints. We can keep the prior diffuse, the full support
unchanged, and every posterior square cost identical to the original.
On almost every history the square cost tends to one. Yet when the
learner chooses between the reward and receiving zero, **every share
from zero to one is a subsequential limit**, under all four ways of
counting decisions below.

[`critical_endpoint_frequencies`](../RatiSLTExamples/EndpointFrequencies.lean)
constructs the prior and proves this on the independent binary stream
with the stated signal and probes. The conclusion includes every
positive tolerance on the change in event probabilities. One prior
works across prices and observation weights.

## Four ways to count a decision

More generally take a uniform reward on $[-R,R]$ for $0<R\le 1$, and
apply the same construction at radius $R$. For predictable probes
$|d_i|\le 1$ and true signal $u\in[-1,1]$, consider paths with
$\sum_i d_i^2=\infty$ and $|u|\ge R$. Write
$I_i=\sum_{j<i} d_j^2/\cosh^2(d_j u)$ for the accumulated Fisher
information. A report at $i$ uses the first $i$ actions.

| Weight $w_i$ for report $i$ | Additional assumption |
| --- | --- |
| $d_i^2$ | None |
| $I_{i+1}-I_i$ | None |
| $\log(8+I_{i+1})-\log(8+I_i)$ | None |
| $1$ | $d_i^2$ nonincreasing |

All four qualify for $d_i=(i+1)^{-\alpha}$ with $0\le\alpha\le1/2$.
The [adaptive and power theorems](../RatiSLTExamples/EndpointFrequencies.lean)
are simultaneous over all eligible radii and gradual sign constructions
on one probability-one event for a given experiment.

## Recovering a posterior from a decision frequency

Let $Y_i$ be the posterior mean reward and let

$$
 F_n(p) = \frac{\sum_{i<n}w_i\,\mathbf 1\{p<Y_i\}}{\sum_{i<n}w_i}.
$$

The strict choice rule counts ties as declines. For a given weighting
the [complete family of pointwise limits](../RatiSLT/EndpointDynamics.lean)
of the curves $F_n$ is as follows.

* Every price $p\le -R$ has limiting share one and every $p\ge R$
  has share zero. [No finite report can attain either endpoint](../RatiSLT/ReportRange.lean).
* Choose any $c\in[-R,R]$ and $v\in[0,1]$. On $-R<p<R$ the curve
  equals one below $c$, zero above $c$, and $v$ at $c$. A **single
  subsequence** realizes all prices in this curve. The value $v$
  has no effect if $c$ is an endpoint.
* Along **any** subsequence with that curve, $Y_n\to c$. Just knowing
  $F_n(c)\to v$ with $0<v<1$ also implies $Y_n\to c$.

For instance, suppose the fraction of decisions favoring the reward
over a guaranteed $R/2$ approaches $0.2$ along some times. The
limiting probability on the positive reward is **$0.75$**. It is
determined by the price. Any interior share would identify the same
mixture. For each continuous payoff $g$, the current posterior mean
and the average of the previous posterior means approach

$$
 t\,g(R)+(1-t)\,g(-R),\qquad t=\frac{c+R}{2R}.
$$

The result holds under every qualifying clock on the same subsequence,
even when the observed fraction used a different clock. At a price
exactly equal to $c$, the fraction involves a discontinuous test.
[There are common subsequences](../RatiSLT/CommonCutoffs.lean) attaining
share zero for every clock and others attaining one for every clock
when $-R<c<R$. The arbitrary interior jump height above is stated
for one chosen weighting at a time.

## Why the past follows the present

Write $G_i$ for the posterior mean of any continuous $g$. Along the
**whole sequence**, almost surely,

$$
 \frac{\sum_{i<n} w_i\,|G_i-G_n|}{\sum_{i<n}w_i}\ \longrightarrow\ 0 .
$$

The [joint history theorem](../RatiSLT/EndpointHistory.lean) gives
the possible limits of the current report for one payoff and the
empirical law of past reports for another. Every such law is a
point mass at the corresponding mixture mean. The posterior on
rewards itself can still put positive mass near both endpoints.
This distinction matters for decisions about risk.

The construction strengthens the [band argument](SLT_ENDPOINTS.md)
in two ways.

1. [Long windows](../RatiSLT/DecisionBlocks.lean) make the weight
   accumulated before window $j$ negligible by its end, even for
   logarithmic Fisher weights. In squared probe time
   $T_n=2+\sum_{i<n}d_i^2$, taking the end far enough that its
   logarithm dominates $(j+1)$ times the start suffices.
2. [Successive target probabilities](../Rati/Learning/SlowTargets.lean)
   differ by a quantity tending to zero. From the start of window
   $j$ to the end of window $j+1$, the sign probability differs
   from $p_j$ by at most

$$
 |p_{j+1}-p_j|+\frac{1}{2(j+1)}+\frac{1}{2(j+2)}.
$$

At any late time use the start of the most recently completed
window. [All reports since then](../RatiSLT/TrackingMixtures.lean)
are close together, and earlier observations have vanishing relative
weight. The [price argument](../Rati/Learning/TrackedPrices.lean)
also applies to [stable posterior ranks](SLT_SIGNAL_COUNTS.md).

At an [interior signal with a boundary atom](SLT_FISHER_RUNS.md),
logarithmic Fisher weighting can give a unique calibrated share.
The outer radius example shows why that conclusion needs hypotheses
on the prior and on the position of the signal.

Run `lake build RatiSLTExamples.EndpointFrequencies` to check the
example, or `bash tools/check_slt.sh` for the full integration and
axiom audit.
