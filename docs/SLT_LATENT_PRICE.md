# When the leading risk ties the price

In the [discount experiment](SLT_VANISHING.md), suppose the reward is
zero and an unknown multiplier $y$ also enters the signal $xy$.
Write $L_t$ for the posterior mean of $x^2$ under independent uniform
priors on $[-1,1]$. The decision is to deploy if $L_t<p_t$.

The leading approximation $L_t\sim 1/\log t$ cannot settle the decision
at $p_t=1/\log t$. The next term can. At that price the limiting
probability of deployment is about **79.87%**. At a price equal to the
mean risk across records the probability is about **62.48%**.
Along [one growing history](SLT_SWITCHING.md), both prices yield
infinitely many decisions of each kind, almost surely.
The same percentages describe [frequencies on that history](SLT_FREQUENCY.md)
with logarithmic information weights and the two-term price for the mean.
At [critical decay](SLT_CRITICAL_PRICES.md), adding the third
term of the reciprocal price reverses which learner can deploy
alone for almost an entire history.
The [largest excursions](SLT_PEAKS.md) have a triple logarithm of
information in the correction, with an additive constant of $\log 2$.

## The first random term

Assume independent fair signs within each row, deterministic signed
multipliers $|d_i|\le 1$, $t=2+\sum_i d_i^2\to\infty$ and standardized
score $Z_t=\sum_i d_i\sigma_i/\sqrt t$. Rows can share observations.
Let $K_t$ be the latent-to-direct Bayes factor for the same record.
For $Z\sim N(0,1)$ put

$$
g(z)=2\,\mathbb E_{U\sim N(z,1)}\log |U|,\qquad \ell=\log t.
$$

The [joint limit](../RatiSLT/CorrectionLimit.lean) is

$$
\left(Z_t,\ \ell-2K_t,\ \ell(\ell L_t-1)\right)
\ \Rightarrow\ (Z,\ g(Z),\ g(Z)).
$$

Every nonnegative integer moment of each correction converges as well.
With $\gamma$ the Euler–Mascheroni constant, the
[mean expansions](../RatiSLT/CorrectionMean.lean) are

$$
\mathbb E L_t=\frac1\ell-\frac{\gamma}{\ell^2}+o(\ell^{-2}),
\qquad
2\mathbb E K_t=\ell+\gamma+o(1).
$$

In particular the mean risk is eventually **below** the leading price
even though a positive fraction of records will exceed it.

## Calibrating the probability of deployment

Write $q_t=\ell(\ell p_t-1)$. The
[calibration theorem](../RatiSLT/LatentPrice.lean) gives

$$
\sup_{p\in\mathbb R}
\left|\Pr(L_t<p)-\Pr\big(g(Z)<\ell(\ell p-1)\big)\right|\to0.
$$

This covers arbitrary deterministic moving prices. The smallest limiting
correction is $g(0)=-\gamma-\log 2$. The correction increases continuously
and strictly with $|Z|$ and is unbounded above.

| Desired limit of $\Pr(L_t<p_t)$ | Necessary and sufficient condition |
| --- | --- |
| Zero | $\limsup q_t\le -\gamma-\log 2$ |
| $\Pr(\lvert Z\rvert<b)$ for $b>0$ | $q_t\to g(b)$ |
| One | $q_t\to+\infty$ |

For a target $\alpha$ strictly between zero and one, take the
$(1+\alpha)/2$ standard normal quantile $b$ and set
$p_t=1/\ell+g(b)/\ell^2$. For example, a 50% target needs approximately
$-0.84793$ as the second coefficient. The mean risk uses $-\gamma$,
about $-0.57722$.

## Certified majorities

The [probability bounds](../RatiSLT/LatentBounds.lean) and
[their finite-record consequence](../RatiSLTExamples/LatentCorrection.lean)
give these strict inequalities for all sufficiently large rows.

| Price | Lower bound | Upper bound |
| --- | ---: | ---: |
| $\mathbb E L_t$ | 0.624754 | 0.624755 |
| $1/\ell$ | 0.798662 | 0.798663 |

These are also strict bounds on the two limits. They give no specific
sample size from which the inequalities hold.

To see how to certify the numbers, set $u(z)=g'(z)/2$. Differentiating
the Gaussian kernel and integrating by parts on either side of zero
gives the [differential equation](../RatiSLT/LogDerivative.lean)
$u'=1-zu$ with $u(0)=0$. Hence

$$
u(z)=z-\int_0^z t u(t)\,dt.
$$

For $z\ge 0$, start with zero as a lower bound and substitute back into
the right side. Each substitution reverses the bound. Integrating gives
bounds on $g(z)-g(0)$ starting with $z^2-z^4/6+z^6/45-\cdots$.
The [same iteration](../Rati/Learning/GaussianSeries.lean) with $1$ in
place of $z$ bounds the [central normal probability](../RatiSLT/NormalBounds.lean).
Eight and nine terms suffice here. For the leading price we also use
[$0.57721566<\gamma<0.57721580$](../Rati/Learning/HarmonicBounds.lean),
obtained by bounding the error after 16 harmonic terms.

## How the proof works

1. The [density of the product](../RatiSLT/ProductLog.lean) is
   $-\log|x|/2$ on $[-1,1]$. It gives the exact identity
   $\ell-2K_t=2\,\mathbb E_{\rm direct}[\log|\sqrt t\,x|]$.
2. A [Gaussian approximation](../RatiSLT/LocalObservable.lean) for
   locally integrable reports with polynomial growth covers the
   singularity at zero. The product identity $2K_t L_t=1-D_t$ for
   direct risk $D_t$ then gives the
   [same correction for the risk](../RatiSLT/LocalLog.lean).
3. The [moment estimates](SLT_AVERAGES.md) justify averaging. Averaging
   $N(Z,1)$ over the random center gives $N(0,2)$. Differentiating
   the Gamma integral at $1/2$ gives
   [the coefficient $-\gamma$](../Rati/Learning/GaussianLog.lean).
4. Pairing the two signs gives a [strict likelihood ratio order](../RatiSLT/NormalOrder.lean)
   for folded Gaussian densities. Thus the limiting probability of a tie
   is zero. [Uniform inversion](../Rati/Learning/ThresholdCurve.lean)
   permits jumps in the finite-record decision probabilities.

## Finite binary examples

Here $d_i=n^{-1/4}$ for each of the $n$ actions, so $t=2+\sqrt n$.
The table evaluates the posterior and integrates over the binomial count.
The convergence can be slow and the discrete thresholds can jump.

| $n$ | $t$ | $\mathbb E L_t$ | $\ell(\ell\mathbb E L_t-1)$ | $\Pr(L_t<\mathbb E L_t)$ | $\Pr(L_t<1/\ell)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 100 | 12 | 0.29451 | −0.66637 | 0.63180 | 0.94311 |
| 10,000 | 102 | 0.19369 | −0.48193 | 0.66795 | 0.82299 |
| 1,000,000 | 1,002 | 0.13485 | −0.47118 | 0.65636 | 0.80260 |
| Limit | $\infty$ | 0 | −0.57722 | 0.62475 | 0.79866 |

The decimals are numerical estimates. The [calculator](../tools/latent_price.py)
checks two quadrature orders and truncates the count at ten standard
deviations and the local reward at 32. It cross-checks the limiting
Gaussian integral with Dawson's integral. Run
`python3 tools/latent_price.py --alpha 0.25` with NumPy and SciPy.

Run `lake build RatiSLTExamples.LatentCorrection` to check the
[Lean theorems for the original two-parameter posterior](../RatiSLTExamples/LatentCorrection.lean).
