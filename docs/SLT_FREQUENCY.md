# How often do the decisions agree?

At the leading price $1/\log t$, the latent learner
[changes its decision infinitely often](SLT_SWITCHING.md). It still
deploys about **79.87%** of the time if each doubling of information
gets equal weight. The same number appears
[across independent experiments](SLT_LATENT_PRICE.md). Here we
observe one history, and the next probe can depend on all previous
actions.

## Which average?

Use the [adaptive discount experiment](SLT_ANYTIME.md) at zero signal.
For a fixed predictable plan with $|d_i|\le 1$, put

$$
t_i=2+\sum_{j=1}^i d_j^2,\qquad
S_i=\sum_{j=1}^i d_j a_j,\qquad Z_i=S_i/\sqrt{t_i}.
$$

A decision made **after** $i$ actions receives weight
$w_i=\log t_{i+1}-\log t_i$. The next mismatch $d_{i+1}$ is already
known at that point. For a property $E_i$ of the record, its fraction is

$$
F_n(E)=\frac{\sum_{i=0}^{n-1} w_i\,\mathbf 1_{E_i}}{\log t_n-\log 2}.
$$

Zero probes get zero weight. Use zero for the fraction before any
information arrives. A unit probe at every step gives approximately
$1/i$ weight per observation before normalization. With
[ordinary counts or information increments](SLT_RUNS.md), every
fraction in $[0,1]$ can instead occur as a subsequential limit.

## Two prices, one limiting score

Write $D_i,L_i$ for posterior means of the loss $x^2$ in the direct
and latent models, respectively. Let $G,N$ be independent standard
normals, $g(z)=2\,\mathbb E\log|z+N|$ and

$$
p(a)=\Pr(1+G^2<a),\qquad q(b)=\Pr(g(G)<b).
$$

On a single event of probability one, whenever $t_n\to\infty$,
the following limits hold **uniformly** over $a,b\in\mathbb R$.

| Event at count $i$ | Limit of $F_n$ |
|---|---|
| Direct deploys at $a/t_i$ | $p(a)$ |
| Latent deploys at $1/\log t_i+b/(\log t_i)^2$ | $q(b)$ |
| Direct deploys and latent chooses safety | $\max(0,p(a)-q(b))$ |
| Latent deploys and direct chooses safety | $\max(0,q(b)-p(a))$ |

The [decision theorems](../RatiSLTExamples/DecisionFrequency.lean)
use strict inequalities. The [comparison theorem](../RatiSLT/ReportFrequency.lean)
allows arbitrary choices at a tie. In particular, choose any $r\ge0$,
$a=1+r^2$ and $b=g(r)$. Both limits are $\Pr(|G|<r)$, and the weighted
frequency of disagreement tends to zero even counting every tie
as a failure to agree. This holds simultaneously for every cutoff.

Uniformity allows the prices' parameters to be selected from all $n$
observations, then used to evaluate every prefix of that record. It
does not cover fitting an unrelated parameter at each prefix. The
[threshold curve](../Rati/Learning/ThresholdCurve.lean) also recovers
a parameter from any limiting frequency strictly between zero and one.

Under [information weighting](SLT_ALIGNMENT.md) the same formulas
hold up to vanishing error with the two deployment shares observed
at the current horizon in place of their limits.

For $b=0$ and $b=-\gamma$, the eventual latent fractions lie in
$(0.798662,0.798663)$ and $(0.624754,0.624755)$, respectively. Here
$\gamma$ is Euler's constant. The latter price uses the first two
terms in the expansion of mean risk across records.

## Why the same Gaussian appears

[`Follows.ae_calibrated`](../RatiSLT/LogOccupation.lean) gives weak
convergence under weighted sampling of the indices along one path,

$$
(Z_i,\ t_iD_i,\ \log t_i\,(\log t_i L_i-1))
\ \Longrightarrow\ (G,\ 1+G^2,\ g(G)).
$$

The formal statements give the score law, the joint cost law, and a
[transfer theorem](../Rati/Learning/OccupationLimit.lean) for continuous
reports with vanishing error. The common score implies nested limiting
deployment sets. Marginal convergence alone would allow much more
disagreement.

1. Set $e_i=d_{i+1}a_{i+1}/\sqrt{t_i}$. The exact recursion is
   $Z_{i+1}=(Z_i+e_i)/\sqrt{1+e_i^2}$ and $w_i=\log(1+e_i^2)$.
   [Expanding powers](../Rati/Learning/ScorePowers.lean) gives

   $$
   \Delta Z_i^{k+1}=(k+1)Z_i^ke_i+
   w_i\left[\frac{k+1}{2}(kZ_i^{k-1}-Z_i^{k+1})+o(1)\right].
   $$

   The term with coefficient $k$ is zero when $k=0$.
2. For every fixed $k$, $\sum_{i<n}Z_i^ke_i=o(\log t_n)$ almost surely.
   Under the fair law the [transformed probes](../RatiSLT/ScoreTransform.lean)
   $Z_i^kd_{i+1}/\sqrt{t_i}$ are predictable. Their accumulated
   squared size is [eventually bounded](../Rati/Learning/ClockCancellation.lean)
   by $3(\log t_n)^{3/2}$. Apply the time-uniform score bound and
   intersect the countably many events.
3. Telescope and divide by total weight. The endpoint vanishes by the
   [iterated logarithm bound](SLT_SWITCHING.md). The remaining
   [moment recurrence](../Rati/Learning/OccupationMoments.lean) is
   $m_0=1$, $m_1=0$, $m_{k+2}=(k+1)m_k$.
4. The [Gaussian method of moments](../Rati/Learning/NormalMoments.lean)
   works for changing probability spaces. Apply it to the
   [discrete sampling measures](../Rati/Learning/OccupationMeasure.lean).
   A Taylor bound on the imaginary axis controls the characteristic
   functions using the next even moment.
5. A Gaussian score hits each fixed price with probability zero.
   Use the marginal curves and the probability that both costs lie
   below matched prices. All three converge uniformly by monotonicity
   and a finite quantile grid. Comparing an arbitrary pair with the
   smaller matched cutoff gives the disagreement formulas.
