# When two oscillating decisions agree

Suppose two learners watch the same [adaptive history](SLT_ANYTIME.md).
Their fractions of deployments can each visit [every part of the
unit interval](SLT_RUNS.md). With matched prices they still agree on
almost all the information received, even if we choose the prices
after seeing the record.

## The prices and the clock

Work at zero signal. Fix a predictable plan with $|d_j|\le 1$. Write
$t_i=2+\sum_{j\le i}d_j^2$, $S_i=\sum_{j\le i}d_j a_j$ and
$Z_i=S_i/\sqrt{t_i}$, with actions indexed from one. Give the decision
after $i$ actions weight $w_i=d_{i+1}^2$. Average over $0\le i<n$,
dividing by $t_n-2$. All limits below hold almost surely on paths
where $t_n\to\infty$.

Deploy when the posterior mean of $x^2$ is below the corresponding
price. For $r\ge 0$ and $N$ standard normal, use

$$
\text{direct}\quad \frac{1+r^2}{t_i},
\qquad
\text{latent}\quad \frac{1}{\log t_i}+\frac{g(r)}{(\log t_i)^2},
\qquad
g(r)=2\,\mathbb E\log|r+N|.
$$

[`Follows.ae_matched`](../RatiSLTExamples/MatchedPrices.lean)
proves the weighted fraction of disagreements or ties goes to zero
**uniformly in $r$**. In fact
[`Follows.ae_aligned`](../RatiSLT/ProbeAlignment.lean)
also compares both decisions with the rule $|Z_i|<r$. At horizon $n$
one may fit $r$ using all $n$ observations and apply it to every
prefix. Choosing a different $r_i$ at every step is outside the claim.

For $d_j=j^{-\alpha}$ with $0\le\alpha<1/2$ these conclusions hold
for ordinary counts too. The [sum estimate](../RatiSLTExamples/Schedules.lean)
gives $1/n\le (1-2\alpha)^{-1}w_i/(t_n-2)$ for every $i<n$.
The comparison loses its finite constant at $\alpha=1/2$.
At that [critical exponent](SLT_CRITICAL_PRICES.md), whenever
$r>0$ and $g(r)\ne 0$, direct deployment alone can occupy
nearly every count on arbitrarily long prefixes.
For a positive cutoff, the [reciprocal price](SLT_RECIPROCAL.md)
restores agreement by ordinary count.

## Estimating disagreement at unequal prices

Take prices $a/t_i$ and $1/\log t_i+b/(\log t_i)^2$. Let $p_n,q_n$
be the observed fractions of strict deployment, and $u_n,v_n$ the
fractions where just the direct or just the latent learner deploys,
with the other strictly preferring safety. Then

$$
u_n=\max(0,p_n-q_n)+o(1), \qquad v_n=\max(0,q_n-p_n)+o(1).
$$

The errors vanish uniformly over $a,b\in\mathbb R$.
[`Follows.ae_empirical`](../RatiSLT/EmpiricalAlignment.lean)
gives information weighting and [`power_empirical`](../RatiSLTExamples/MatchedPrices.lean)
gives ordinary counts below the critical exponent. Compare the formula
for [logarithmic weights](SLT_FREQUENCY.md), where $p_n,q_n$ themselves
have limits. Here we use their actual values at the current horizon.

To see why this works, order the two prices by the corresponding
absolute score cutoffs. Away from errors at the smaller cutoff, one
deployment set is contained in the other. The
[deterministic inequality](../Rati/Learning/NestedFrequency.lean)
bounds the error in each estimate by the fraction of exceptional times.

## Bounding time near a threshold

Let $c(t)=10+\log\log t$. The [posterior estimates](../RatiSLT/ProbeAlignment.lean)
and [two-sided bound](../RatiSLT/LogShiftModulus.lean)

$$
\frac{y^2-x^2}{1+y^2}\le g(y)-g(x)\le y^2-x^2\qquad (0\le x\le y)
$$

place every late classification error within $1/(4c(t_i))$ of the
cutoff in absolute score. A shrinking width alone need not imply
a vanishing fraction of visits.

* Smooth the absolute value at width $h=\sqrt t/c(t)$ around
  $S-r\sqrt t$. The [Huber slope](../Rati/Learning/HuberStep.lean)
  is clipped to $[-1,1]$. When the entire next score step lies
  inside the quadratic region, the gain over its tangent is
  $d_{i+1}^2/(2h)$. [Telescoping](../Rati/Learning/HuberPath.lean)
  bounds the accumulated weight by endpoint terms, center motion
  and the score transformed by that slope.
* The [transformed probes](../RatiSLT/ProbeHuber.lean) are predictable
  with smaller or equal information. The fair law therefore gives a
  [simultaneous bound](../Rati/Learning/UniformGrid.lean) on a sequence
  of finite grids of centers. The grid chosen at $t_n$ is sufficiently
  fine for all earlier times.
* [`GridPath.fraction_bound`](../Rati/Learning/HuberCount.lean)
  bounds the fraction near any signed level, excluding initial
  times with $h<2$, by $108/\sqrt{c(t_n)}$ eventually. Combine
  the two signs and drop the finite initial segment. This bound
  proves convergence without a deterministic starting horizon.
