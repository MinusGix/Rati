# Which growing prices get crossed forever?

In the [adaptive discount experiment](SLT_ANYTIME.md) let $t=2+\sum d_i^2$
and fix an eventually nondecreasing function $B(t)\to\infty$.
At zero reward, compare the learners on **the same record**, using
different prices for safety.

| Learner | Posterior deployment cost | Price of safety |
| --- | --- | --- |
| Direct signal $x$ | $D$ | $B(t)/t$ |
| Latent signal $xy$ | $L$ | $1/\log t+\log B(t)/(\log t)^2$ |

The deployment loss is $x^2$. The priors on $x,y$ are independent
uniforms on $[-1,1]$. The plan can pick any $|d_i|\le1$ from the
preceding actions. For each such plan and each fixed $B$, almost
surely on histories where $t\to\infty$, form the series

$$
t_j=\exp(10\cdot 2^j),\qquad
\sum_{j\ge0}2^j \sqrt{B(t_j)}\,\exp[-B(t_j)/2].
$$

Only its tail matters. The conclusions of
[`price_test`](../RatiSLTExamples/BoundaryPrice.lean) are strict.

* **Convergence** gives eventual simultaneous deployment.
* **Divergence** gives infinitely many simultaneous choices of safety
  and infinitely many simultaneous deployments.

The second conclusion permits disagreement at other times. The
[margin result](../RatiSLT/CostBoundary.lean) holds on a single
probability-one event for all constant shifts $B+c$. It also applies
to any path-dependent bounded change of the boundary by comparison
with two constant shifts. Choosing an arbitrary unbounded function
of the observed history after seeing it is outside the test.

## The two endpoint prices

Set $W=\log\log t$ and $B=2W$. Each term is eventually
$\sqrt{2\log(10\cdot 2^j)}/10$, so the series diverges. In particular
both learners keep switching at the exact endpoints

$$
\frac{2W}{t},\qquad
\frac{1}{\log t}+\frac{\log W+\log 2}{(\log t)^2}.
$$

See [`endpoint_prices`](../RatiSLTExamples/BoundaryPrice.lean).
The [leading limits](SLT_SWITCHING.md) alone would also allow a path
to approach these boundaries forever from below.

The [integral form and higher corrections](SLT_ITERATED.md) show
that the next coefficient in $B$ is exactly $3$ at scale $\log W$.
At that coefficient both decisions still recur.

## Why this series?

Write $S=\sum d_i a_i$ for signs $a_i=\pm1$. For each shift $u$
there is a likelihood ratio with leading exponent $uS-tu^2/2$.
Put $a=2^j$. For $\exp(10a)\le t<\exp(20a)$, monotonicity gives two
constant bounds on the standardized threshold. Use the left endpoint
$z=\sqrt{B(t_j)}$ for the upper estimate. For the converse use $\sqrt{B(t_{j+2})}$ to include
one step of overshoot. This shift of indices changes the tail sum
by a factor of four.

Average likelihood ratios with density proportional to $1/u$ over
a range of log length proportional to $a$. At a height $S/\sqrt t=z$,
the peak of the likelihood is near $u=z/\sqrt t$, with width of
order $1/\sqrt t$. Its contribution has scale $e^{z^2/2}/(az)$.
The [mixture estimates](../RatiSLT/LogTilt.lean) give both bounds,
including the contribution at small $u$.

1. The [upper bound](../RatiSLT/EpochUpper.lean) uses shifts from
   $e^{-11a}$ to $e^{-4a}$. At a positive crossing, the mixture has
   at least the mass from $z\le u\sqrt t\le z+1$. An ever-crossing
   inequality bounds the probability by $14e^{1/2}az e^{-z^2/2}$
   for $1\le z\le a$. Larger heights are eventually excluded by the
   leading upper law. This direction works for the centered score at
   any true signal and needs no bound on the probe size.
2. For the [converse](../RatiSLT/EpochLower.lean) use only the
   observations whose parent clock is in the epoch. The mixture over
   $[e^{-9a},e^{-6a}]$ forgets the initial score. A
   [uniform error bound](../RatiSLT/EpochError.lean) controls the
   fourth-order likelihood term. At exit even the smallest shift
   has negligible likelihood on a path satisfying the leading upper law.
3. [Stop](../RatiSLT/BinaryStop.lean) each mixture at the first
   crossing of a level $M$ of order $1+e^{z^2/2}/(az)$. The stopped
   value $F$ is at most $2M$ by fairness. The nonnegative position
   $1-(F-1/2)/(2M)$ starts at $1-1/(4M)$. If the series diverges,
   [products of these entry values](../RatiSLT/EpochStake.lean) on
   every tail tend to zero. Only one position can change at each node.
   Thus infinitely many mixtures must cross, since otherwise their
   terminal values would eventually all be at most $1/2$.
4. The [score test](../RatiSLT/ProbeBoundary.lean) follows by comparing
   each mixture with its peak. A fixed shift of $B$ changes the series
   by bounded factors. The direct level $tD$ differs from $S^2/t$ by
   $1+o(1)$. The exponential of the latent correction differs from
   $tD$ by a bounded amount, with a [gap tending to two](SLT_PEAKS.md)
   on large excursions. These comparisons transfer the test to prices.

The [series definition](../Rati/Learning/LogBoundary.lean) calls
convergence `LogEpoch.UpperClass B`. The proof works in information
time even when waiting times depend on all earlier signs.
