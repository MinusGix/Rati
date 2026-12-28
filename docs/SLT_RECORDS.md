# What a single record says about reward

For the [discount experiment](SLT_VANISHING.md) at zero reward,
one observable number suffices to approximate the posterior squared
reward **simultaneously for all choices of model weights**. This
includes policies for choosing the weights after seeing the record.

Use deterministic signed multipliers $|d_i|\le1$ and write
$\sigma_i=1$ or $-1$ for the observed action. Put

$$
t=2+\sum_i d_i^2,\qquad
Z_t=\frac{\sum_i d_i\sigma_i}{\sqrt t},\qquad
M(z)=\sqrt{2\pi}\exp(z^2/2).
$$

The actions are independent fair coins within each row. Across horizons
one can retain observations or start afresh. Assume $t\to\infty$.
The [score limit](../RatiSLT/LocalScore.lean) is $Z_t\Rightarrow Z$
where $Z$ is standard normal. No individual multiplier has to vanish.

## A formula for all odds

Use the [three models](SLT_NULL_CHOICE.md) with prior odds
$r:1:\rho$ for null, direct and latent. The respective observable
signals are $0,x,xy$ and the continuous coordinates have independent
uniform priors on $[-1,1]$. Deployment costs $x^2$ with $x=0$ in
the null model. Let $A$ be the posterior cost of deployment.

The [uniform approximation](../RatiSLT/LocalProfile.lean) is

$$
\widehat A(t,z,r,\rho)=
\frac{(1+z^2)/t+\rho/2}
{1+2r\sqrt t/M(z)+\rho\log(t)/2}.
$$

For every $\epsilon>0$, with probability tending to one,

$$
\left|\frac{A}{\widehat A(t,Z_t,r,\rho)}-1\right|<\epsilon
\qquad\text{for every } r,\rho\ge0 .
$$

There is no upper bound on either weight. The direct model must
have positive weight to use this parametrization. The formula
separates the weight at which latent risk matters in the numerator
from the much larger weight at which latent evidence dominates the
denominator. The null contributes only to the denominator.

Use $D$ and $L$ for the posterior costs conditional on the direct
and latent models. Even when the direct and latent models are
considered separately, the [two limits](../RatiSLT/LocalFactor.lean)
behave differently.

$$
tD\Rightarrow 1+Z^2,\qquad
(\log t)L\xrightarrow{P}1 .
$$

The first cost retains sampling variability at its natural scale.
The second has a fixed leading coefficient. Both costs concern a
posterior draw of the reward. Evaluating a point estimate of $x$
would be a different decision problem.

## What controls the error

In the direct model write $U=\sqrt t\,x$. For every $\delta>0$
there is a finite $C_\delta$ such that, at all sufficiently large
horizons, with probability at least $1-\delta$,

$$
\left|\mathbb E[g(U)\mid\text{record, direct}]
-\int g(u)\,dN(Z_t,1)(u)\right|\le C_\delta/t
$$

simultaneously for every measurable $|g(u)|\le 1+u^2$.
This [posterior approximation](../RatiSLT/LocalLimit.lean) covers
event probabilities and second moments. For a fixed bound on
$|Z_t|$, [an explicit integral](../RatiSLT/LocalIntegral.lean)
controls the error in the unnormalized integral. The
[likelihood expansion](../RatiSLT/LocalGaussian.lean) includes both
the quartic remainder inside the prior interval and truncation of
the Gaussian tails. The [normalization step](../RatiSLT/LocalPosterior.lean)
uses a lower bound on the same integral with $g=1$.

The exact [cost identity](../RatiSLT/ProductProfile.lean), with
$N,K$ the null and latent Bayes factors against direct, gives

$$
A=\frac{D+\rho(1-D)/2}{1+rN+\rho K}.
$$

The [direct evidence](../RatiSLT/LocalMass.lean) gives
$N\sim_P 2\sqrt t/M(Z_t)$ and the
[product bounds](../RatiSLT/ProductOdds.lean) give
$\log t-tD\le 2K\le\log t+2e^{1/2}$ once $t\ge3$.
A ratio of two positive weighted sums with matching weights stays
between the smallest and largest ratios of the terms. This is why
the relative error can be controlled for all weights at once.

The [general transfer lemma](../Rati/Learning/TightReport.lean)
applies a local calculation around each possible score to a tight
sequence of observed scores. Other high-probability estimates may
use the same record. There is no independence requirement between
such estimates and the score.

For the joint sampling law and the chance of changing the action,
see [calibrating disagreement](SLT_DISAGREEMENT.md).
For averages over records see the [posterior cutoff](SLT_CUTOFF.md).
Rare large scores can change arithmetic means even though the
approximation above holds with probability tending to one.
[Uniform moment estimates](SLT_AVERAGES.md) control the effect of those
records for the two individual risks and the relative change.

Run `lake build RatiSLT.LocalProfile` to check the results.
