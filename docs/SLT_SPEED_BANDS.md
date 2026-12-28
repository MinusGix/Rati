# How much does the learner need to know about the decay speed?

An agent's discount mismatch at age $i$ is proportional to $i^{-\alpha}$.
We retain one independent action at each age $i=1,\ldots,n$. Its log odds
are $2x i^{-\alpha}$, where $-1\le x\le1$ and $0\le a\le\alpha\le b\le1/2$.
The learner knows the interval $[a,b]$. The same exponent is used
throughout the history. This is the direct signal in the
[shaping experiment](SLT_VANISHING.md#experiment).

**Example.** For the fixed interval $[0.20,0.21]$, the optimal
worst-case squared error for estimating $x$ has order
$(\log n)^2 n^{-0.58}$. Deciding the sign has worst-case expected
regret of order $n^{-0.29}$. Moving the threshold from zero to $1/4$
raises that regret by a factor of order $\log n$. Choosing between
deployment cost $x^2$ and a safe cost of $1/16$ has the same extra
factor. These conclusions allow the learner to use the entire record.

## Three minimax rates

Write

$$
B=\sum_{i=1}^n i^{-2b},\quad \sigma=B^{-1/2},\quad
H=1+(1-2b)\log n,\quad U=(b-a)\log n.
$$

$B$ is the information at the fastest possible decay. For a price
parameter $0\le t\le 1/2$, put

$$
r(t)=\sigma+\min\{t,\ t U,\ H\sigma\}.
$$

Each row gives the order of the best worst-case expected loss over
the reward and exponent rectangle. The loss in a decision is the
value lost relative to knowing the reward. A wrong action costs the
size of the gap. Ties cost zero.

| Task | Loss on a record | Minimax order |
| --- | --- | --- |
| Estimate reward | $(\widehat x-x)^2$ | $\sigma^2+\min\{U^2,H^2\sigma^2\}$ |
| Choose between values $x$ and $t$ | $\lvert x-t\rvert$ on error | $r(t)$ |
| Choose between costs $x^2$ and $t^2$ | $\lvert x^2-t^2\rvert$ on error | $t\min\{t,r(t)\}$ |

The constants are uniform over $a,b,t$ and $\log n\ge16$. Thus the
interval and price may change with the horizon. There is no prior.
The [estimation lower bound](../RatiSLTExamples/BandMinimax.lean)
includes every real-valued estimator and every randomized rule with
finitely many reports. The [decision lower bounds](../RatiSLTExamples/BandDecisions.lean)
allow any probability of taking the first action on each record.
All upper bounds have deterministic witnesses.

* **Known speed.** When $a=b$, the price of uncertainty vanishes.
  The estimation error is of order $1/B$ and the signed regret is
  of order $1/\sqrt B$ at every allowed price.
* **Fixed interval with $a<b<1/2$.** $B$ has order $n^{1-2b}$.
  Learning the sign costs the same order as with $b$ known. At
  positive fixed prices both decisions pay an extra logarithm.
  [Posterior cost at true zero](SLT_HISTORY_EVIDENCE.md) can have
  order $1/B$ even though minimax estimation over all rewards costs
  order $(\log n)^2/B$.
* **Approaching the boundary.** If $(1-2b)\log n$ stays bounded then
  $H$ stays bounded and $B$ has order $\log n$. The estimation rate
  agrees with the [two integer counts](SLT_HISTORY_SPEED.md) at $b=1/2$.
* **Very cheap safety.** If $t\le\sigma$, always taking safety is
  optimal up to a constant, even for known speed. Its worst-case
  regret is $t^2$. At $t=0$ it is exactly zero.

## Which observations carry the information?

The proof uses the equivalent scales

$$
h=4+(1-2b)\log n/4,\qquad T=(\log n)/h,\qquad I=n^{1-2b}T.
$$

Here $h\asymp H$ and $e^{-12}I/2\le B\le10I$. These
[finite bounds](../RatiSLTExamples/BandScale.lean) keep constants
uniform across the transition at $1/2$. The Lean formulas use $h$
and $I$, including when deciding which rule to use.

Take action signs with weights $i^{-b}$ in the
[two windows](../RatiSLTExamples/BandWindows.lean)

$$
ne^{-3T}<i\le ne^{-2T},\qquad ne^{-T}<i\le n.
$$

Both capture at least $e^{-12}I/2$ in squared weights. On log age
each window has length $T$ and they are separated by $T$.
[Convexity of the exponential](../RatiSLTExamples/PowerSeparation.lean)
ensures that rescaled predictors differing by $x-y$ at age one
remain separated by at least $\lvert x-y\rvert/(1+2h)$ throughout
one window, possibly with reversed order. Thus at least one expected
count separates the rewards. A [real-valued inverse](../RatiSLTExamples/BandFit.lean)
costs order $h^2/I$ in squared error. This construction assumes the
horizon is available and uses real weights.

When the interval is narrow the [estimator](../RatiSLTExamples/BandEstimator.lean)
can fit the lower endpoint $a$. The [misspecification bound](../RatiSLT/RobustEstimate.lean)
adds at most a constant times $U^2$ to the inverse information rate.

## Why the decision threshold matters

A [single count](../RatiSLTExamples/BandDecision.lean) with weights
$i^{-b}$ can be compared to its expected value at $(t,b)$. Take its
absolute value for a magnitude comparison. At rewards above $t$ the
true mean for the signed comparison is at least the benchmark. Below
$t e^{-U}$ it is at most the benchmark. The ambiguity between these
two rewards has width at most $t\min\{1,U\}$. It disappears at zero.

The [decision rule](../RatiSLTExamples/BandRegret.lean) switches to
the two-window fit when extrapolation is more precise. For the
quadratic decision it can also take safety outright. The
[regret calculation](../Rati/Learning/BinaryDecision.lean) bounds
the squared-cost gap on an error by $2t$ times the magnitude error
plus the square of that error.

For the lower bound, compare rewards and exponents

$$
(c,b)\qquad\text{and}\qquad(c n^{-d}, b-d).
$$

The predictors agree exactly at the last age. At earlier ages their
difference in absolute value is at most $c d\,i^{-b}\log(n/i)$.
The [weighted spread](../RatiSLTExamples/BandSpread.lean) satisfies

$$
\sum_{i=1}^n i^{-2b}\log^2(n/i)\le 360 I T^2.
$$

This bounds the KL divergence and hence the distinguishability of
the records. For estimation take $c=1$ and a [small speed change](../RatiSLTExamples/BandPair.lean)
within the interval. For a positive price choose
$c=2t/(1+n^{-d})$. Then the two rewards lie equally far on either
side of $t$. The [price-dependent pair](../RatiSLTExamples/BandPricePair.lean)
keeps total variation at most $1/2$ while realizing the ambiguity
term. A second pair at the same speed supplies the ordinary sampling
error, clipped at $t$ when both rewards must be nonnegative.
