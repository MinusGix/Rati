# How fast can the price grow for one prior?

In period $i$, each of $N_i$ new people gives $m_i$ signs.
Their individual signal $X\in[-1,1]$ is drawn from an unknown
population $\mu$. Conditional on that signal, their signs are
independent with mean $\tanh(d_i X)$. Keep all records.

For a fresh signal predict $+1$ at loss $c_n(1-X)^2$ or $-1$
at loss $(1+X)^2$. Fix a prior $\rho$ on populations with
mass $0<p<1$ at $H=\delta_{+1}$. Suppose $c_n\to\infty$.
The fraction of no-data regret remaining is computed using
**the same prior and price** at both horizons.

## The criterion

Let $B_n=\sum_{i<n}N_i m_i d_i^2$. Assume $B_n\to\infty$ and
$\sup_i m_i d_i^2<\infty$. Record lengths need no separate bound.
Under this assumption, divergence of $B_n$ is equivalent to
[pooling the first moment](../RatiSLT/EndpointExposure.lean).
No rate of decay or sign restriction on $d_i$ is needed.

Use $K(\mu)=1-E_\mu X$ and $b(\mu)=E_\mu(1-X)^2$. Suppose

$$
\int_{\{K\le r\}} b(\mu)\,d\rho(\mu)
=\Theta\bigl(r^\lambda(-\log r)^{q-1}\bigr),\qquad \lambda>0 .
$$

Put $s_n=c_n(\sqrt{B_n})^{-\lambda}(\log\sqrt{B_n})^{q-1}$.
[`PredictionVolume`](../RatiSLTExamples/PredictionVolume.lean)
gives all three cases.

* The fraction tends to zero **iff** $s_n\to0$.
* The fraction tends to one **iff** $s_n\to\infty$.
* When $s_n$ stays between positive constants, the fraction
  stays bounded away from zero and one.

The [general proof](SLT_WEIGHTED_PRICE.md) uses a posterior
quantile under records drawn from $H$. In this model it requires
two estimates, both uniform over populations.

## Why the mean gives the resolution

For one person's $m$ signs let $p$ be the record law at $H$
and $q$ that at $\mu$. The [centered moment expansion](../RatiSLT/EndpointMoments.lean)
bounds the squared density discrepancy by

$$
\sum_y\frac{(p(y)-q(y))^2}{p(y)}
\le \bigl((1+4d^2\cosh^2 d)^m-1\bigr)K(\mu)^2 .
$$

Indeed $|\tanh(dx)-\tanh d|\le |d|(1-x)$, and one can keep one
factor of $1-x$ in every positive moment before integration.
The [resulting bound](../RatiSLT/EndpointDistance.lean) on
triangular discrimination is at most a constant times $md^2 K^2$
when $md^2$ is bounded. Summing over people gives total variation
at most a constant times $\sqrt{B_n} K$.

For the opposite direction, multiply the [sign weights](../RatiSLT/EndpointSign.lean)

$$
1+t d_i(y-\tanh d_i),\qquad y\in\{-1,1\}.
$$

At $H$ each has expectation one. For small $t>0$ the second
moment and the expectation of the reciprocal are at most
$\exp(8t^2 d_i^2)$. For another population, first multiply
the weights conditional on the person's signal. Only then
[average over that signal](../RatiSLT/RecordSuppression.lean).
The expectation of one person's product is bounded by
$\exp(-a t m_i d_i^2 K(\mu))$ for a constant $a>0$.

The [product over people](../RatiSLT/ExposureTilt.lean) thus
has expectation at most $\exp(-a t B_n K(\mu))$. Choosing
$t=c/(a\sqrt{B_n})$ works eventually for any fixed $c>0$.
Both moment bounds at $H$ remain finite uniformly in $n$.
This verifies [`endpoint_scale`](../RatiSLT/EndpointResolution.lean).

[Learning for every fixed prior](SLT_FIXED_PRICE_PRIORS.md)
allows completely irregular prior mass near $H$. The volume
criterion here concerns a single prior with the stated power
and logarithmic behavior.

[Holding the prior law of the mean fixed](SLT_EQUAL_MEAN_PRIORS.md)
still leaves a full interval of possible critical price powers.
