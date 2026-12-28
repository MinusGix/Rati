# Recovering two prior weights from two risk summaries

Consider the [discount experiment](SLT_VANISHING.md) at zero reward.
Suppose two analysts report how much adding a latent explanation
changes posterior risk. They publish two averages over repeated records.
Can one infer which weights they gave the models?

At the critical scale the two numbers identify **both scaled prior odds**.
One of the averages ignores the null odds to first order. Reading the
other alongside it reveals how much weight was given to zero reward.

The conclusion concerns limiting sampling averages of reported risks.
It gives no way to identify an analyst's prior from actions alone.

## The two numbers

Use independent fair signs within each row, deterministic multipliers
$|d_i|\le 1$ and $t=2+\sum_i d_i^2\to\infty$. Prior odds for the
[null, direct and latent models](SLT_NULL_CHOICE.md) are $r:1:\rho$.
Both $r$ and $\rho$ may vary deterministically with the row, including
zero. With $Y$ the posterior expected $x^2$ before adding the latent
model and $A$ its value after, set

$$
i_t=\mathbb E[1-Y/A],\quad j_t=1-\mathbb E Y/\mathbb E A,\quad
q=t\rho,\quad a=\sqrt t\,r.
$$

The [first curve](SLT_AVERAGES.md) is $m(q)=\mathbb E[q/(2(1+Z^2)+q)]$,
where $Z$ is standard normal. For the second curve define

$$
H(z)=\sqrt{\pi/2}\,\exp(z^2/2),\qquad
s_a(z)=\frac{H(z)}{a+H(z)},\qquad
G(a)=\frac{\mathbb E[(1+Z^2)s_a(Z)]}{\mathbb E s_a(Z)}.
$$

The [two approximations](../RatiSLT/PriorRecovery.lean) hold uniformly
over $r\ge 0$ and $0\le q\le B$ for each fixed $B>0$,

$$
i_t=m(q)+o(1),\qquad
j_t=\frac{q}{2G(a)+q}+o(1).
$$

In the first approximation the restriction $q\le B$ can also be dropped.
For the second, [relative accuracy](SLT_MOVING_ODDS.md) holds for
every $q\ge0$ if $\log(1+r)=o(t)$. This determines when $i_t$ and
$j_t$ can approach opposite endpoints.

## Inverting the averages

For any $c>0$, the following rows are equivalences in both directions.
The first covers every finite $b\ge 0$.

| Limiting pair $(i_t,j_t)$ | Behavior of the prior odds |
| --- | --- |
| $(m(c), c/(2G(b)+c))$ | $t\rho\to c$ and $\sqrt t\,r\to b$ |
| $(m(c),0)$ | $t\rho\to c$ and $\sqrt t\,r\to\infty$ |

[The Gaussian curve](../RatiSLT/NormalSelection.lean) $G$ is continuous
and strictly increasing from 2 to infinity. Consequently, if
$i_t\to m(c)$, the largest possible limiting $j_t$ is $c/(4+c)$.
It is attained exactly when $r=o(1/\sqrt t)$. Every smaller nonnegative
limit is attainable. Even $r=t^{-1/4}$ gives the same vanishing limit
for $j_t$ as a fixed positive null weight.

By the strict lower bound $m(c)>c/(4+c)$ there is a gap for every
$c>0$. The [separation theorem](../RatiSLTExamples/PriorRecovery.lean)
also covers oscillating odds. For $0<b\le B$ there is a fixed $\delta>0$
such that for all sufficiently large horizons,

$$
j_t+\delta<i_t\quad \text{for every }r\ge0,\quad b\le t\rho\le B.
$$

For example, with $t\rho=2$, an asymptotic ratio-of-means effect above
one third would contradict the deterministic weight model, even though
the mean record effect is necessarily above one third.

[Choosing the weight from the data](SLT_ADAPTIVE_ODDS.md) changes the
bound. A single score threshold can even reverse the ordering.

## Why the null odds enter

In the null versus direct comparison let $S$ be the posterior
probability of the direct model and $D$ its conditional risk. Then
$Y=SD$. The scale that controls $j_t$ is

$$
G_t(a)=t\frac{\mathbb E Y}{\mathbb E S}
      =\frac{\mathbb E[(tD)S]}{\mathbb E S}.
$$

This is the mean of $tD$ among records sampled with probability $S$.
Increasing the prior odds against the direct model selects more heavily
for records with high evidence for it. [At finite sample size](../RatiSLT/PosteriorOrder.lean)
both direct evidence and direct risk increase with the absolute score.
A [likelihood ratio comparison](../Rati/Learning/WeightedOrder.lean)
therefore makes $G_t$ nondecreasing.

For fixed $a$, the [joint sampling limit](../RatiSLT/NullCalibration.lean)
takes $(S,tD)$ to $(s_a(Z),1+Z^2)$. A [moment bound on the risk](../Rati/Learning/WeakMean.lean)
justifies taking means. The scaled evidence $H(Z)$ has infinite mean.
Indeed, multiplying $H$ by the standard normal density gives the
constant $1/2$ over the entire line. Since $H$ is bounded where
$1+Z^2$ is bounded, the [selection theorem](../Rati/Learning/SelectionLimit.lean)
forces $G(a)\to\infty$ as $a\to\infty$.

Finally, [monotone calibration](../Rati/Learning/ScaleCurve.lean)
makes $1/G_t$ converge uniformly to $1/G$ on the entire half-line.
The [finite-sample error from adding the latent model](../RatiSLT/SmallEffect.lean)
is bounded by $\rho(1+\log t+2e^{1/2})$ for $\rho\le1$ and $t\ge3$,
independently of $r$. This gives the second approximation.

Run `lake build RatiSLTExamples.PriorRecovery` to check the example.
