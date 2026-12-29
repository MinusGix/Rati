# The cost of a confidence guarantee

In the [retained sign experiment](SLT_PREDICTION_VOLUME.md), a
mistake on a population consisting entirely of $+1$ costs four.
Suppose we require a very small chance of that mistake. How much
more expensive can prediction become on other populations?

Let $H$ be the population concentrated at $+1$. Let $d_n$ see
all the data, with randomization allowed. Write $u_n(w)$ for the
probability that the rule chooses $+1$ when the population is $w$.
For any $U_n\to\infty$ the requirement is

$$
1-u_n(H)\le e^{-U_n}\quad\text{for every sufficiently large }n.
$$

This is a sampling guarantee conditional on $H$. It concerns
the probability of a decision, regardless of the posterior
probability assigned to $H$. Loss is $C_n(1-X)^2$ for $+1$,
$(1+X)^2$ for $-1$, with $C_n\to\infty$. Learning means that
expected regret against the better sign at the true population
tends to zero, integrated over the prior and the records.

[Optimizing over miss probabilities](SLT_REGRET_CORRECTION.md)
also gives the rate of unconstrained Bayes regret for priors
with a positive atom and a small enough boundary contribution.

For bounded information per person, $\sup_i m_i d_i^2<\infty$,
write $B_n=\sum_{i<n}N_i m_i d_i^2$ for squared exposure. The
confidence guarantee replaces $B_n$ by **$B_n/U_n$**. In
particular the relevant radius in mean is $\sqrt{U_n/B_n}$.

## One exposure, two very different outcomes

Take price $B_n^{2/3}$ and miss tolerance $e^{-\sqrt{B_n}}$.
Let $B_n\to\infty$. Start with the same positive prior mass
$0<p<1$ at $H$. Otherwise draw $v$ uniformly from the unit
interval. The two [priors](SLT_EQUAL_MEAN_PRIORS.md) even have
the same law of $E X=1-2v$ on the continuous part.

| Change from $H$ | With no miss constraint | Under the confidence constraint |
| --- | --- | --- |
| Move a fraction $v$ of people to $-1$ | Can learn | Every feasible rule has regret tending to infinity |
| Move everybody to $1-2v$ | Can learn | Can still learn |

[`confidence_separation`](../RatiSLTExamples/ConfidenceCosts.lean)
proves the comparison for an interval of powers. The first row's
constrained regret has optimal order $B_n^{1/6}$. The required
confidence makes the rule choose $+1$ on records compatible with
too much costly contamination.

More generally, move a fraction $v^{1-z}$ to $1-2v^z$, where
$0\le z\le1$. If $C_n=B_n^\delta$ and $U_n=B_n^\kappa$ with
$\delta,\kappa>0$, [learning with the guarantee](../RatiSLTExamples/ConfidenceThresholds.lean)
is possible exactly when

$$
\delta < (1-\kappa)(1+z/2).
$$

For $0<\kappa<1$, at equality the best feasible regret stays
between two positive constants. Above equality its order is
$B_n^{\delta-(1-\kappa)(1+z/2)}$. This follows from the
[two regret bounds](../RatiSLT/ConfidenceRegret.lean) and
[`confidence_priced_power`](../RatiSLTExamples/ConfidenceThresholds.lean).

## A single fixed prior with a volume law

Let $K(w)=1-E_w X$ and $b(w)=E_w(1-X)^2$. Suppose that the
[cost-weighted sublevel volume](SLT_WEIGHTED_PRICE.md) satisfies

$$
V(t)=\int_{K(w)\le t} b(w)\,d\pi(w)
=\Theta(t^\lambda(-\log t)^{m-1})
$$

near zero. The [exact criterion](../RatiSLTExamples/ConfidenceThresholds.lean)
is

$$
B_n/U_n\to\infty,\qquad C_n V(\sqrt{U_n/B_n})\to0.
$$

There is no atom assumption here. For the first condition, if
$B_n/U_n$ repeatedly stays bounded, any feasible decision takes
$+1$ with probability at least one half throughout a
[fixed neighborhood](../RatiSLT/ConfidenceObstruction.lean) on
those horizons. This costs too much under any such volume law.

When $B_n/U_n\to\infty$, [a single deterministic rule](../RatiSLTExamples/PredictionConfidence.lean)
learns simultaneously for every price and every prior with a
volume law for which the two conditions hold.

## What if the prior is completely unknown?

For **all fixed priors**, including those without a volume law,
[the criterion](../RatiSLTExamples/ConfidentPrediction.lean) is

$$
B_n/U_n\to\infty,\qquad C_n=O(\sqrt{B_n/U_n}).
$$

It applies both to a single deterministic rule learning under
every fixed prior and to allowing each prior to choose its own
randomized rule. The limit is taken prior by prior. One can
include equality in the exponent test $\delta\le(1-\kappa)/2$.
In the [unconstrained problem](SLT_COMMON_RULE.md) the two orders
of quantifiers have different boundaries.

If the criterion fails, $p$ can be prescribed anywhere in
$(0,1)$. One fixed prior with mass $p$ at $H$ makes regret
diverge along the same increasing sequence of horizons for
**every** rule meeting the confidence guarantee. The
[general argument](../RatiSLT/ConfidenceBoundary.lean) uses
a power bound $b\le L K^r$ with a matching lower example at
every small radius. Its price threshold is $O(R_n^r)$ at
inverse resolution $R_n$.

## Proof ingredients

Set $R_n=\sqrt{B_n/U_n}$. For [retained signs](../RatiSLT/ExposureConfidence.lean)
the two ingredients below hold with fixed constants.

* A likelihood ratio second moment bounded by
  $\exp(A B_n K(w)^2)$ transfers the endpoint constraint to
  acceptance of at least one half for $K(w)\le c/R_n$.
* A positive tilt with inverse moment at most $\exp(A' U_n)$
  at $H$ has mean at most $\exp(-U_n R_n K(w))$ at $w$.
  Accept if the tilt exceeds $\exp(-(A'+1)U_n)$. The
  [finite bounds](../RatiSLT/ConfidenceTest.lean) give the miss
  guarantee and $u_n(w)\le\exp(A'+1)\exp(-R_n K(w))$.

Integrating gives [matching lower and upper orders](../RatiSLT/ConfidenceVolume.lean)
for $\int b(w)u_n(w)\,d\pi(w)$. The lower bound is simultaneous
over all feasible decisions at that horizon. The upper rule is
independent of the measure used for integration. Finally the
[regret inequalities](../RatiSLT/RuleEnvelope.lean) convert this
to an expected loss, with additive errors tending to zero.
For arbitrary priors at the inclusive boundary, the
[upper rule](../RatiSLT/ConfidentUniversal.lean) keeps the priced
cost uniformly bounded in the state while making it vanish at
each fixed state. Dominated convergence finishes the argument.
