# How fast does Bayes regret vanish?

In the [retained sign experiment](SLT_PREDICTION_VOLUME.md),
let $B=\sum_{i<n}N_i m_i d_i^2\to\infty$, with bounded
$m_i d_i^2$. The observer predicts a fresh $X\in[-1,1]$.
Predicting $+1$ costs $C(1-X)^2$ and predicting $-1$ costs
$(1+X)^2$. We study the minimum expected **regret**, averaged
over both the prior and the records. The benchmark knows the
population and chooses the better sign. We impose no constraint
on the probability of either decision.

## Two equally priced decisions

Start with mass $0<p<1$ on the population $H$ concentrated at
$+1$. Otherwise draw $v$ uniformly from $[0,1]$. Move a fraction
$v^{1-z}$ of the population to $1-2v^z$. Every choice of
$z\in[0,1]$ gives exactly the same law of the mean, $1-2v$ on
this component. The expected loss of predicting $+1$ is
$4Cv^{1+z}$.

At price $C=B$ these two priors both learn.

| Change in the population | Order of integrated Bayes regret |
| --- | --- |
| Move a fraction $\sqrt v$ by $2\sqrt v$ | $B^{-1/4}(\log B)^{5/4}$ |
| Move everyone by $2v$ | $B^{-1/2}(\log B)^{3/2}$ |

[`equalMean_faster`](../RatiSLTExamples/RegretComparison.lean)
proves the little-o comparison for any two shapes in their common
range below. The data collection schedule is identical. Conditional
record laws need not agree given the mean.

[Matching these rates with one rule](SLT_SHARED_RATES.md) is
possible for this pair. A countable family of priors shows how
simultaneous optimality can fail.

Write $A=1+z/2$. At $C=B^\delta$ the
[power price formula](../RatiSLTExamples/UniformRates.lean) is

$$
R_n=\Theta\!\left(B^{\delta-A}(\log B)^A\right)
\qquad\text{for }(1+z)/2\le\delta<A.
$$

Close to the [critical price](SLT_EQUAL_MEAN_PRIORS.md) the
logarithm itself changes. At $C=B^A/(\log B)^\beta$ for any
$\beta>0$, [`uniform_log_rate`](../RatiSLTExamples/RegretComparison.lean)
gives

$$
R_n=\Theta\!\left((\log B)^{-\beta}(\log\log B)^A\right).
$$

## The volume calculation

More generally, the two expected costs are $a(w)$ and $C b(w)$,
with $C\to\infty$, $b$ zero precisely at $x$, $a(x)>0$, and
$p=\pi(\{x\})>0$. Use the [cost-weighted volume](SLT_WEIGHTED_PRICE.md)
for discrepancy $K$,

$$
V(t)=\int_{K\le t} b\,d\pi
=\Theta(t^\lambda(-\log t)^{m-1}),\qquad \lambda>0.
$$

Let $T\to\infty$ be inverse resolution and set

$$
s=C T^{-\lambda}(\log T)^{m-1},\quad
U=\log(1/s),\quad L=s U^{\lambda/2}.
$$

Assume $s\to0$. The [general rate theorem](../RatiSLT/OptimalRate.lean)
gives **$R_n=\Theta(L)$** under the following two hypotheses.

1. The [confidence bounds](SLT_CONFIDENCE.md) apply at every
   fixed positive multiple $cU$, at inverse resolution $T/\sqrt{cU}$.
   [For retained signs](../RatiSLTExamples/PredictionRates.lean)
   this follows from the two exposure assumptions above, with
   $T=\sqrt B$ and $K=1-E X$.
2. The contribution of the moving decision boundary obeys
   $D(C/2)=o(L)$, where
   $D(u)=\int (a-u b)_+\,d\pi-p\,a(x)$. This is the regret of
   always taking the first action away from the endpoint at price $u$.

A [sufficient condition](../RatiSLT/BoundaryTail.lean) for the
second hypothesis uses just the weighted volume. If
$b\ge gK^r$ almost everywhere, $g>0$ and $0<r<\lambda$, it
suffices that

$$
(T/\sqrt U)^r=o(C).
$$

In particular $C\ge c_0 T^r$ eventually for some $c_0>0$ suffices.
For sign prediction one always has $b\ge K^2$. On the
[equal-mean paths](../RatiSLTExamples/EqualMeanRates.lean)
one can use $r=1+z$, including for nonuniform distributions
of $v$ with a positive volume exponent. Smaller prices may
bring other parts of the prior into play. These sufficient
conditions do not establish the rate there.

On the contamination path $z=0$, [an explicit threshold test](SLT_MOVING_SWITCH.md)
covers the smaller power prices and quantifies the cost of a shrinking
atom, even when its mass depends on the horizon.

## Why the extra logarithm appears

* For an upper bound, ask the rule to miss the free action at
  $x$ with probability at most $e^{-U}=s$. This costs at most
  $p\,a(x)s$ at $x$. The volume paid for elsewhere has order
  $C V(\sqrt U/T)=\Theta(L)$.
* For a lower bound use the weaker target $e^{-U/2}=\sqrt s$.
  A rule missing more often already pays more than order $L$
  at the atom. Any rule meeting this target must still pay for a
  neighborhood of radius proportional to $\sqrt U/T$. The
  [regret inequalities](../RatiSLT/OptimalRateBounds.lean)
  subtract at most $D(C/2)$.
* The [rescaling argument](../RatiSLT/ConfidenceInflation.lean)
  uses $\log U=o(\log T)$. The log power in the volume changes
  by a factor tending to one, while the power of the radius
  contributes $U^{\lambda/2}$.

To bound the boundary term, compare $D(t^r)$ with $D((2t)^r)$.
Only states with $a>t^r b$ can contribute to the drop. There
$tK$ is bounded, so the [drop](../RatiSLT/BoundaryIncrement.lean)
is at most a constant times $t^r\int e^{-tK}b\,d\pi$. The
SLT Laplace bounds and a [doubling argument](../RatiSLT/DyadicBound.lean)
give $D(t^r)=O(t^{r-\lambda}(\log t)^{m-1})$ since
$\lambda>r$. Taking $t=T/\sqrt U$ proves the sufficient condition.
