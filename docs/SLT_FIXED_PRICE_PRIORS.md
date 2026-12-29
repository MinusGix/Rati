# Keeping the prior fixed as the price changes

One new person gives two signs each period, the mismatch is
$i^{-1/8}$ starting at $i=1$, and all records are retained.
For the next signal $X$, predict $+1$ at loss $c_n(1-X)^2$
or $-1$ at loss $(1+X)^2$. Take $c_n=n^{1/3}$.

* For **every fixed prior** on the distribution of $X$, the
  integrated regret of the posterior optimal action tends to zero.
* The **supremum over priors** of that regret tends to four,
  the same limit as with no observations.

[`cube_root_separation`](../RatiSLTExamples/PredictionPriorSeparation.lean)
proves the two statements together after dividing both sides by
the common [no-data benchmark](SLT_RELATIVE.md) $4c_n/(1+c_n)$,
which tends to four. These two limits put the quantifiers in
different orders.

## Which prices separate the two?

Write $r_n(\pi)$ for the prior's integrated regret divided by the
common benchmark, and $r_n=\sup_\pi r_n(\pi)$. This normalization
uses the worst no-data risk. A particular prior can have a much
smaller no-data risk of its own.

Suppose $|d_i|=i^{-\alpha}$ with $\alpha>0$, the nondecreasing
number of people per period is comparable to $i^\beta$ for
$\beta\ge0$, and each gives between two and a bounded number of
signs. For $c_n=n^\delta$ with $\delta>0$, set $G=1+\beta$.

| Question | Exact condition |
| --- | --- |
| Does $r_n\to0$? | $4\alpha+2\delta<G$ |
| Does $r_n\to1$? | $4\alpha+2\delta>G$ |
| Does $r_n(\pi)\to0$ for every fixed $\pi$? | $2\alpha+2\delta\le G$ |

The first two conditions come from [the value of the records](SLT_VALUE_LIMITS.md).
The third [also works with one sign per person](../RatiSLTExamples/FixedPriorPower.lean).
At $2\alpha=G$ a price $(\log n)^\delta$ permits every fixed
prior to learn exactly for $0<\delta\le1/2$.

For the opening design, the worst prior loses all relative
value above $\delta=1/4$. Every fixed prior still learns
through $\delta=3/8$, including equality.
[One rule independent of the prior](SLT_COMMON_RULE.md) succeeds
for all these fixed priors up to the strict boundary $\delta<3/8$.
This includes the cube-root price.

## Arbitrary schedules

Let $m_i$ be the number of signs given by each of $N_i$ people
and let $d_i$ be the signed mismatch. Assume only that
$m_i d_i^2$ is bounded. Empty panels, irregular schedules,
and unbounded record lengths are allowed. Define

$$
B_{1,n}=\sum_{i\le n} N_i\min(1,m_i d_i^2),
\qquad \tau_{1,n}=(1+B_{1,n})^{-1/2}.
$$

For $c_n\to\infty$ the [exact test](../RatiSLTExamples/FixedPriorThreshold.lean) is

$$
\bigl(\forall\pi,\ r_n(\pi)\to0\bigr)
\quad\Longleftrightarrow\quad c_n\tau_{1,n}=O(1).
$$

If the price alternates between extremes, take
$q_n=\max(c_n,1/c_n)\to\infty$ for eventually positive prices.
[Reflecting the prior](../RatiSLTExamples/MirrorPrior.lean)
replaces $c_n$ in the test by $q_n$. For the paired designs
attaining the [first two moment rates](SLT_MOMENT_RATES.md)
with at least one informative sign, the exact separation is
bounded $q_n\tau_{1,n}$ together with $q_n\tau_{2,n}\to\infty$.

## Why the mean suffices locally

Let $H=\delta_{+1}$ be the pure upper population and
$b(\mu)=E_\mu(1-X)^2$. Apply the [general endpoint test](SLT_ENDPOINT_TEST.md).
It asks how large $b$ can be for populations within one unit
of triangular discrimination from $H$ in the expected record counts.

* [Upper bound](../RatiSLT/EndpointPrecision.lean). A bounded
  mismatch keeps the derivative of $\tanh$ bounded below on
  the relevant interval. Since $X\le1$, the response differences
  all have one sign. A [record estimate](../RatiSLT/EndpointResponse.lean)
  gives $1-E_\mu X\lesssim \tau_{1,n}$ for close populations.
  The [costly loss](../RatiSLTExamples/EndpointPrediction.lean)
  is at most $2(1-E_\mu X)$.
* [Lower bound](../RatiSLT/EndpointAlternatives.lean). Replace
  a fraction $a\tau_{1,n}$ of $H$ by $\delta_{-1}$, for a
  sufficiently small fixed $a>0$. The change stays inside the
  unit ball and has costly loss exactly $4a\tau_{1,n}$.

[The same argument](../RatiSLT/EndpointLearning.lean) works for
other continuous affine costly losses vanishing precisely at $H$
and bounded by a constant times the mean displacement.
Worst priors can move *both* populations away from $H$ and
match their means, bringing the second moment into play.

## What one prior can lose

For $c_n\to\infty$, [the asymptotic upper bound](../RatiSLTExamples/PriorRelativeRisk.lean)
for $r_n(\pi)$ is $\pi(\{H\})$. A prior giving all its mass
to $H$ has zero regret. Hence every fixed prior eventually
stays below a constant strictly less than one.

If the all-priors test fails, for **any** $0<s<1$ one can
[fix a single prior](../RatiSLTExamples/FixedPriorThreshold.lean)
with atom $s$ at $H$ whose normalized risk approaches $s$
along a sequence of late horizons. The construction uses
countably many alternatives. The statement gives a subsequential
limit and makes no claim of convergence along all horizons.

Compared with [that prior's own no-data risk](SLT_ENDPOINT_POSTERIOR.md),
the fraction remaining tends to one along the same subsequence.

With a [power-log law for the weighted volume](SLT_PREDICTION_VOLUME.md),
one can determine the actual threshold for an individual prior.
