# Identical mean distributions, opposite values of data

Consider the [retained sign records](SLT_PREDICTION_VOLUME.md).
Write $B=B_n=\sum_{i<n}N_i m_i d_i^2$. Assume $B_n\to\infty$
and $\sup_i m_i d_i^2<\infty$. Predict a fresh signal $X$ as
$+1$ at loss $c_n(1-X)^2$ or $-1$ at loss $(1+X)^2$.

Both priors assign mass $0<p<1$ to the pure population $H=\delta_1$.
Otherwise draw $u$ uniformly from $[0,1]$ and choose the following
population. Each row uses its own posterior optimal decision.

| Population given $u$ | Mean | $E(1-X)^2$ | Critical price |
| --- | --- | --- | --- |
| Fraction $u$ at $-1$, rest at $+1$ | $1-2u$ | $4u$ | $B$ |
| Everyone at $1-2u$ | $1-2u$ | $4u^2$ | $B^{3/2}$ |

At **any** price $B^\delta$ with $1<\delta<3/2$, the first
prior loses the entire value of the data in the limit, while
the second learns. More precisely, integrated regret divided
by that prior's own no-data regret tends to **one** and **zero**,
respectively. Both no-data regrets tend to $4p$.

[`same_mean_separation`](../RatiSLTExamples/EqualMeanPrices.lean)
includes the equality of the prior distributions of the mean.
The observation laws need not coincide at a fixed $u$.
[Using a single decision rule](SLT_RISK_BUDGET.md) raises a
stronger issue. Any rule learning under the second prior pays
more than every constant multiple of $B^{\delta-1}$ under the first.

## The full range

Write $K=1-E X$ and $b=E(1-X)^2$. For any population on
$[-1,1]$,

$$
K^2\le b\le 2K .
$$

Suppose the component away from the atom has
$P(K\le r)=\Theta(r^\ell(-\log r)^{\theta-1})$, with $\ell>0$.
If the volume weighted by $b$ has exponents $(\lambda,q)$, the
[exponent bounds](../RatiSLTExamples/PredictionExponents.lean) give

$$
\ell+1\le\lambda\le\ell+2 .
$$

At the left endpoint $q\le\theta$. At the right endpoint
$q\ge\theta$. The proof uses [weighting by a power](../RatiSLT/LossWeight.lean),
[comparison of weights](../RatiSLT/SlabOrder.lean) and the fact
that [adding an atom at zero cost](../RatiSLT/SlabVolume.lean)
only rescales the weighted volume.

[Every intermediate power](../RatiSLTExamples/EqualMeanVolume.lean)
is attained with $q=\theta$. For $a\in[0,1]$, place a fraction
$u^{1-a}$ of the population at $1-2u^a$, leaving the rest at $+1$.
This gives $K=2u$ and $b=4u^{1+a}$. Using the same law of $u$
and the same endpoint mass [for all these priors](../RatiSLT/EqualMeanPriors.lean)
gives $\lambda=\ell+1+a$. For uniform $u$ the critical price is
$B^{1+a/2}$. At that price the regret fraction stays bounded
away from both zero and one.

[Below that price](SLT_REGRET_CORRECTION.md) the same family
can have strictly different rates of vanishing regret. For
instance $a=1/2$ and $a=1$ both learn at price $B$, with a
polynomial advantage for the latter.

## A reversal from the logarithm alone

Keep the first row of the table, and set $T=\sqrt B$. Use price
$B/\sqrt{\log T}$. Change only the law used to draw $u$.

* One uniform factor gives $(\lambda,q)=(2,1)$ and vanishing
  relative regret.
* The product of two independent uniform factors gives
  $(\lambda,q)=(2,2)$ and full relative regret.

[`logarithmic_example`](../RatiSLTExamples/ProductPrediction.lean)
follows from the [product volume theorem](../RatiSLT/ProductRadius.lean)
and the [price comparison](../RatiSLTExamples/LogVolumePrices.lean).
For any positive $\ell$ one can take the product of $k+1$ absolute
uniform factors on $[-1,1]$ and raise it to $1/\ell$. At price
$T^{\ell+1+a}/(\log T)^\beta$ the learner retains all value for
$\beta>k$, loses all value for $\beta<k$ and stays strictly
between these extremes for $\beta=k$.
