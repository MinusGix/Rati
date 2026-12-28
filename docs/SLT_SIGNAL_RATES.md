# How much does hidden decay cost at a nonzero signal?

Observe one independent binary action at each age $i=1,\ldots,n$.
The true log odds are $2x i^{-b}$. The learner uses $2z i^{-\alpha}$
with one unknown signal and speed shared across the history. In the
[discount experiment](SLT_VANISHING.md#experiment), $z$ is either the
reward $R$ or its product $RY$ with a hidden amplitude.

Fix $0<|x|\le1$ and $0<b\le1/2$. For a concrete case take independent
uniform priors for $R$ and $Y$ on $[-1,1]$ and for $\alpha$ on
$[a,c]$ with $0\le a<b\le c$. The upper endpoint may exceed $1/2$.
The [lower endpoint](#when-both-constraints-bind) $a=b$, including
$b=0$, needs a correction only when the signal has maximal magnitude.

## Two widths

Write $\Pi_n$ for posterior expectation on the realized sequence of actions.
Both reward models have the following [sharp rates](../RatiSLTExamples/SignalProduct.lean).

| Posterior loss | Fixed $0<b<1/2$ | $b=1/2$ |
| --- | --- | --- |
| $\Pi_n[(z-x)^2]$ | $(\log n)^2/n^{1-2b}$ | $1/\log n$ |
| $\Pi_n[\min(1,(\alpha-b)^2)]$ | $1/n^{1-2b}$ | $1/(\log n)^3$ |

Each entry gives the two-sided order **both in probability and in mean
over the observations**. The loss concerns a posterior draw. The
unclipped speed loss has the same order on a fixed bounded interval.
Clipping keeps the theorem applicable to unbounded speed priors.
These results complement the [almost sure upper bounds](SLT_NONZERO.md#posterior-rates-on-one-history)
under weaker prior assumptions. Constants can depend on the fixed truth.
At $x=0$, speed drops out of the observation law entirely and
[the answer changes](SLT_HISTORY_EVIDENCE.md).

To understand the logarithm, put

$$
h=4+(1-2b)\log n/4,\qquad T=\log n/h,\qquad
I=n^{1-2b}T,\qquad \sigma=I^{-1/2}.
$$

The [window estimates](SLT_SPEED_BANDS.md) show that $I$ is comparable to
$\sum_{i=1}^n i^{-2b}$. A change in speed of size $v=\sigma/T$ can be
offset at age $n$ by replacing $x$ with $x n^{\alpha-b}$. The signal
then moves by order $w=v\log n=h\sigma$. The two rows of the table are
$w^2$ and $v^2$. At criticality the data span a growing interval of
log ages, so $T$ is of order $\log n$ and $h$ stays bounded.

## How the evidence separates the models

Let $Z$ be the integrated likelihood divided by the likelihood of the
true record. The supported region has speed width $v$. At each speed,
the signal fits in an interval of width $\sigma$ centered near
$x n^{\alpha-b}$. Its center can move much farther than $\sigma$.

* The direct model has $Z$ of order $\sigma v=1/(IT)$.
* The latent model has the same order when $0<|x|<1$.
* At $|x|=1$, its evidence is of order $\sigma v w$. Both factors
  of a near-maximal product must be near endpoints. Integrating
  [the lengths of the allowed intervals](../RatiSLTExamples/SignalProduct.lean)
  gives the extra factor $w$.

For these evidence statements, a scale $r_n$ means
$\mathbb E_{x,b}|\log Z-\log r_n|=O(1)$. This
[log estimate](../RatiSLT/LogRate.lean) implies two-sided order
in probability. The arithmetic mean of relative evidence for a
normalized prior is always one, by summing over records. The Lean
statements for $Z$ use Lebesgue measure on the interval and square,
which introduces fixed factors of two and four. The Bayes factors
use normalized priors.

Write $K$ for the latent to direct Bayes factor. With the same speed
prior in each model and $0<|x|<1$, [the almost sure limit](SLT_NONZERO.md#what-survives-model-averaging)
is $-\log |x|$. At $|x|=1$, [the rate of convergence to zero](../RatiSLTExamples/SignalFactor.lean)
is $w$ in probability, with bounded mean absolute log error.
If the relative prior odds of the latent model are $\rho_n>0$,
put $u_n=\rho_n w$ at an endpoint. The posterior probabilities of
the direct and latent models have respective scales

$$
\frac1{1+u_n},\qquad \frac{u_n}{1+u_n}.
$$

Thus the prior odds needed to keep both models competitive are of
order $1/w$. These odds can vary with sample size.

## A moving price for safety

At a maximal signal the squared reward must equal one, even though
the latent reward's sign remains ambiguous. Let $C_n$ be the
posterior deployment cost $\Pi_n[R^2]$. For both models,
$1-C_n$ has order $w$ in probability and in mean. This also holds
for [every convex combination](../RatiSLTExamples/SignalAverages.lean)
of the two costs, including selecting a single model using the same
data. A weight chosen this way need not come from Bayesian conditioning.

The calculation uses the latent conditional reward cost
$G(z)=\int_0^1(z^2)^s\,ds$. The [bounds on the logarithmic mean](../RatiSLT/ProductMean.lean)
give $|z|\le G(z)\le(1+z^2)/2$. In particular, at either endpoint,

$$
0\le (1-G(z))-\frac{1-z^2}2 \le \frac{(z-x)^2}2.
$$

Consider a safe alternative costing $1-t_n$ with $t_n>0$. The true
cost of deploying is one. When $t_n=o(w)$, the posterior recommends
deployment with probability tending to one. When $w=o(t_n)$ it
recommends safety with probability tending to one. The
[decision theorem](../RatiSLTExamples/SignalPrices.lean) uses strict
preferences and leaves the case of comparable scales open.

## When both constraints bind

For a nondegenerate uniform interval $[a,c]$ with $0\le a\le b\le c$,
$b\le1/2$, the [full rate theorem](../RatiSLTExamples/IntervalRates.lean)
gives the following rule. Define two widths $W,V$ by

| True parameter | $W$ for the signal | $V$ for speed |
| --- | --- | --- |
| $a=b$ and $\lvert x\rvert=1$ | $\sigma$ | $\sigma/\log n$ |
| All other nonzero signals and speeds | $h\sigma$ | $\sigma/T$ |

Both posterior squared losses have orders $W^2$ and $V^2$ in
probability and in mean. The direct evidence scale is $\sigma V$.
The product evidence scale is $\sigma V$ for interior signals and
$\sigma V W$ for maximal signals. At a maximal signal, use $W$ in
place of $w$ in the Bayes factor, model probability and price results
above. At $b=1/2$, $h=4$ and the two rows differ by constant factors.

Why does the speed floor matter only at the corner? When $\alpha>b$,
the signal matching the terminal predictor is $x n^{\alpha-b}$.
[At an interior signal](../RatiSLTExamples/FasterStrip.lean) there is
room for this increase. A whole interval of such alternatives stays
[close over the entire record](../RatiSLTExamples/FasterDistance.lean).
At a maximal signal, increasing $|z|$ is impossible. When $a=b$,
decreasing $\alpha$ is also impossible. Both changes push the
terminal magnitude down. If the clipped joint discrepancy is
$e<1/2$, [the constraint](../RatiSLTExamples/CornerGeometry.lean) gives

$$
|z-x|\le 2e,\qquad (\alpha-b)\log n\le 2e.
$$

The [upper volume estimate](../RatiSLTExamples/CornerVolume.lean) now
matches [a rectangle of alternatives](../RatiSLTExamples/CornerRectangle.lean)
with signal displacement of order $\sigma$ and speed displacement of
order $\sigma/\log n$. The [loss bounds](../RatiSLTExamples/CornerLoss.lean)
also cover distant alternatives. This proves the sharp rates without
a Gaussian approximation.

With [known speed](../RatiSLTExamples/CornerAtom.lean), the signal
width is $\sigma$ at every nonzero signal, and speed error is exactly
zero. Direct evidence has scale $\sigma$, and product evidence gains a
further factor $\sigma$ only at a maximal signal. The same evidence
and signal rates hold at $|x|=1$ when the prior puts any fixed positive
mass on the true speed and all other mass on faster speeds. In this
last case speed error need not be zero.

### Two correct priors give opposite decisions

Fix $0\le a<b<c$, $b<1/2$ and $|x|=1$. The two speed priors are
uniform on $[a,c]$ and $[b,c]$. Both contain the truth. Set
$t_n=\sqrt h\,\sigma$ and price safety at $1-t_n$. The gap $t_n$
lies strictly between the two scales asymptotically, since $h\to\infty$.

Let $D_n,L_n$ be the two costs under the wider prior and $D'_n,L'_n$
the costs under the narrower one. The [strict reversal](../RatiSLTExamples/CornerPrices.lean)
holds on the same action history with probability tending to one,

$$
\max(D_n,L_n) < 1-t_n < \min(D'_n,L'_n).
$$

All mixtures of the wider prior's two models recommend deployment.
All mixtures of the narrower prior's models recommend safety.
The true deployment cost is one, so safety wins by $t_n$. The
choice can disagree with high probability even as that regret
vanishes. This example uses a price that changes with the horizon.
Any fixed price strictly below one eventually leads both learners
to choose safety almost surely by the [fixed-truth limits](SLT_NONZERO.md).

## Conditions beyond uniform priors

The [general theorem](../RatiSLTExamples/SignalSharp.lean) allows a
finite prior on an arbitrary measurable parameter space, a measurable
signal $z=f(\theta)$ bounded by one in absolute value and an independent
finite measure on nonnegative speeds. The [local conditions](../RatiSLTExamples/SignalVolumes.lean)
use fixed positive constants in these comparisons.

* At $|t|\le |x|$ and $0<r\le1$, signal mass in $[t-r,t+r]$ is at
  least a constant times $r(|x|-|t|)^k$. For $|t-x|+r$ sufficiently
  small it is at most a constant times $r(|t-x|+r)^k$.
* For small $r>0$, speed mass in $[b-2r,b-r]$ is at least a
  constant times $M(r)$. For all $s\ge1$ speed mass in
  $[b-sr,b+sr]$ is at most a constant times $s^q M(r)$, with
  $M(r)\ge r^q$. Here $k,q$ are nonnegative integers.

The evidence scale becomes $\sigma w^k M(v)$. Different speed priors
for the two models multiply the Bayes factor scale by
$M_{\rm latent}(v)/M_{\rm direct}(v)$. The loss scales are unchanged.
Uniform speeds have $M(r)=r$. For the direct prior $k=0$. The
product has $k=1$ at an endpoint and $k=0$ elsewhere away from zero.

## Why the lower and upper rates match

The [binary posterior theorem](../RatiSLT/LocalRates.lean) works
with any true sequence of half log odds. It uses a finite set of
contrasts, a nonnegative discrepancy $H_n$ detected by them, and a
local set $S_n$ of alternatives. One sufficient set of
[volume conditions](../RatiSLT/LocalVolumes.lean) is

1. $S_n$ has prior mass at least $c r_n$ and the sum of squared
   differences of the candidate and true half log odds is bounded
   there.
2. The prior mass of $\{H_n\le s\}$ is at most $C s^d r_n$ for
   $s\ge1$.

A [reflected likelihood](../RatiSLT/RelativeEvidence.lean) bounds
the inverse relative evidence. The [contrast tests](../RatiSLT/Detection.lean)
control the opposite log tail and an exponential posterior moment.
A nonnegative loss bounded below by $c' s_n$ on $S_n$ and bounded
above by $C's_n\exp(H_n/4)$ everywhere up to null sets then has
posterior scale $s_n$ in mean and in probability.

Here $S_n$ is a [strip](../RatiSLTExamples/SignalStrip.lean)
with $\alpha\in[b-2v,b-v]$ and $|z-x n^{\alpha-b}|\le |x|\sigma/4$.
Both losses are large enough on this same strip, yet the
[predictors stay close](../RatiSLTExamples/SignalStripDistance.lean).
The reverse bound uses [two contrasts](../RatiSLTExamples/SignalDetection.lean)
and a [volume estimate by speed sections](../RatiSLTExamples/SignalVolumeUpper.lean).
This argument works with the actual random likelihood on every prefix.

Build all the examples with `lake build RatiSLTExamples.IntervalRates`.
The Lean namespace is `Rati.SLT.DiscountProbe.Ages.SpeedBand`.
