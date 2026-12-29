# Why reciprocal calibration breaks at zero

In the [discount experiment](SLT_IRRATIONALITY.md) the two learners
price safety using the same fair actions. At a positive cutoff the
[reciprocal price](SLT_RECIPROCAL.md) makes them agree on almost
all decisions by ordinary count. At zero it gives **every possible
subsequential disagreement fraction**.

Let $B=\sum_{j\le n}d_j^2$, $t=B+2$ and
$g_0=g(0)=-\gamma-\log 2$. Keep the direct price at $1/t$. Here is
what happens for [critical decay](../RatiSLTExamples/OriginPrices.lean),
$d_j=1/\sqrt j$, on almost every history.

| Latent price for safety | Ordinary count of disagreements or ties |
|---|---|
| $1/\log t+g_0/(\log t)^2$ | [Eventually none](SLT_SWITCHING.md#why-the-endpoint-decisions-are-strict) |
| $1/(\log t-g_0)$ | Every subsequential fraction in $[0,1]$ |
| $(1-1/B)/(\log B-g_0)$ | Fraction tends to zero |

Prices in the table are given for sufficiently large $B$. The direct
learner eventually chooses safety in every row. In the middle row even
**strict deployment by the latent learner alone** has the full interval
of frequencies. [`OriginPath.zero_counts`](../RatiSLT/OriginReciprocal.lean)
and its companion results hold for bounded predictable probes whenever
$jd_j^2$ is eventually bounded above and bounded away from zero on the
realized path.

## The effective threshold

Write $S=\sum d_j\sigma_j$ for the raw score. The two posterior costs
$D$ and $L$ have useful [coordinates near the origin](../RatiSLT/OriginReports.lean),

$$
U=B(BD-1),\qquad V=B\left(\log B-g_0-\frac{1-1/B}{L}\right).
$$

Each recovers $S^2$ for small scores. For any fixed nonnegative integers
$m,k$, [the error theorem](../RatiSLT/OriginAccuracy.lean) puts both
coordinates in

$$
[\min(S^2,(\log t)^m)-e,\ S^2+e],\qquad e=o((\log t)^{-k}).
$$

Setting $L=1/(\log t-g_0)$ gives the exact threshold for $V$,

$$
r_0(B)=\log t-g_0-B\log(t/B),\qquad
0\le r_0(B)-(\log t-g_0-2)\le 4/t.
$$

As $r_0$ diverges, bounded raw scores eventually imply strict latent
deployment. [Local support](SLT_LOCAL_SUPPORT.md) supplies arbitrarily
long intervals of bounded scores in information time. Other intervals
near standardized score one lead to strict safety. Either type of
interval can account for almost all observations in a prefix.

## Matching nearby prices

A common threshold $r$ on $U$ and $V$ gives the prices

$$
P_D=\frac{1+r/B}{B},\qquad
P_L=\frac{1-1/B}{\log B-g_0-r/B}.
$$

[The formal definitions](../RatiSLT/OriginPrices.lean) cap the latent
price at one for large shifts by flooring its denominator at $1-1/B$.
For each fixed upper bound on $r$, the cap is eventually inactive.
Disagreement including ties [vanishes uniformly](../RatiSLT/OriginAlignment.lean)
over that range of fixed thresholds. At $r\le0$, even weak deployment
has vanishing frequency for both learners. In particular the direct
price can stay at $1/t$ in the last row of the table.
For different fixed thresholds, [the positive parts must agree](SLT_SIGNED.md#what-remains-free-when-deployment-is-fixed)
for the disagreement fraction to vanish.

## Where the extra precision comes from

Let $Q=\sum d_j^4$. The [quadratic approximation](../RatiSLT/QuarticKernel.lean)
in the coordinate $\sqrt B\,x$ has a fourth-order remainder. Its
[posterior error](../RatiSLT/QuarticReports.lean) on bounded standardized
scores is $O((1+Q)/B^2)$, including for the singular log moment. For
[one moving history](../RatiSLT/QuarticPrecision.lean) with $S^2/t=o(\log t)$
the error is $o((1+Q)/t^q)$ for every $q<2$. The estimates use
$|d_j|\le1$ and $B\to\infty$.

The [origin bounds](../RatiSLT/FourthGrowth.lean) require only
$Q=o(t^p)$ for some $p<1$. [Harmonic probing](../RatiSLT/ProbeFourth.lean)
has bounded $Q$. The numerator $1-1/B$ in the matched latent price
comes from the [exact identity](../RatiSLT/ProductOdds.lean)
$2\,\mathrm{factor}\cdot L=1-D$, where the factor is latent evidence
divided by direct evidence.
