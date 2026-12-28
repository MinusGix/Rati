# One cutoff for signal and reward

How much of the mean posterior loss comes from records we keep?
In the [three-model example](SLT_HIDDEN_REWARD.md), an exact rule
minimizes both kinds of loss at every sample size. Its advantage over
random selection can be large for one loss and vanish for the other.

Use the notation $B_0$ for the posterior probability of a non-null
branch. For $p>0$ write $B_p$ for the posterior moment of the signal
$|u|^p$ and $A_p$ for that of the underlying reward $|x|^p$.
For a report $F$, the retained share under a rule $h$ is

$$
 C_F(h)=\frac{\mathbb E[hF]}{\mathbb E F},\qquad 0\le h\le 1.
$$

Expectations use the sampling law with zero reward. Independent fair
choices within each row suffice. A rule may use the entire record.

## Finite samples

Choose any target $b\in[0,1]$ for $C_{B_0}$. Retain records in
increasing order of the absolute score $|\sum_i d_i(2a_i-1)|$
with actions encoded by $a_i\in\{0,1\}$. Choose a common probability
of retention for records tied at the boundary to hit $b$ exactly.

[This rule](../RatiSLT/PosteriorCut.lean) simultaneously minimizes
$C_{B_p}$ and $C_{A_p}$ for **every** $p>0$. Any rule attaining one
of these minima agrees with it almost surely off the tie. These
claims hold for arbitrary finite nonnegative prior odds $r:1:\rho$,
even when all scores coincide. Holding a share of another reward
moment fixed instead can produce [a crossing](SLT_POWER_CROSSING.md).

Here is why the two losses give the same answer. Integrating out
the multiplier gives three densities against the uniform signal
measure, before multiplying by the likelihood. For $s=|u|>0$,

| Numerator | Density |
| --- | --- |
| $B_0$ | $1-\rho\log s$ |
| $B_p$ | $s^p(1-\rho\log s)$ |
| $A_p$ | $s^p+(\rho/p)(1-s^p)$ |

Each of the last two densities divided by the first is strictly
increasing in $s$. For [reward](../RatiSLT/RewardDensity.lean)
the numerator alone can even be decreasing. Folding the likelihood
about zero gives a hyperbolic cosine. Its likelihood ratios are
strictly ordered, and an [integral determinant](../Rati/Learning/IntegralOrder.lean)
preserves the order through integration, including the logarithmic
singularity. Thus $B_p/B_0$ and $A_p/B_0$ give the
[exact same ranking](../RatiSLT/SignalRanking.lean) as absolute
score. The [quantile](../Rati/Learning/ScoreCut.lean) and
[equality argument](../Rati/Learning/ScoreOptimal.lean) apply to
any such strict ranking with finite score range.

## Sharp tradeoffs at growing information

Assume $|d_i|\le1$, $t=2+\sum_i d_i^2\to\infty$ and the
[adjusted odds conditions](SLT_HIDDEN_REWARD.md#means-at-moving-odds)
$U\to\infty$, $\log U=o(t)$. The odds can change with sample size.
Write $g=1-\mathbb E B_p/\mathbb E A_p$ and
$X=Z_t^2/(2\log U)$ where $Z_t$ is the score divided by $\sqrt t$.
For a rule with $C_{B_0}(h)=b$, put

$$
 F_g(b)=(1-g)b^{p+1}+gb.
$$

The [reward share](../RatiSLT/SignalLorenz.lean) lies between
$F_g(b)-o(1)$ and $1-F_g(1-b)+o(1)$. For the signal the bounds
use $F_0$. Errors are uniform over rules. Every pair in either
region, including moving targets, is attainable up to vanishing
error in both coordinates by retaining a score interval $x<X\le y$.

In fact, for moving targets $b$ and rules satisfying
$C_{B_0}(h)-b\to0$, the [equality condition](../Rati/Learning/MixedStability.lean)
is

$$
 C_{A_p}(h)-F_g(b)\to0
 \iff
 (1-g)\,C_{B_0}\bigl(|h-1_{\{X\le b^2\}}|\bigr)\to0.
$$

Thus the exact ordering can persist while the cost of violating it
vanishes. At $g\to1$ every rule attains the same leading reward share
at a given $b$. The signal share still distinguishes the rules.
The [next order](SLT_ENTROPY.md) recovers a unique optimal reward
cutoff and shows where the power law gives way to an entropy curve.

## The most discriminating event

Let $d(F,H)$ be the [total variation](../Rati/Learning/ReportTV.lean)
between the two report-weighted sampling laws. This is the largest
absolute difference in retained shares over all rules, attained by
a deterministic event. Write $k=p+1$, $b_*=(1/k)^{1/(k-1)}$ and
$D=b_*-b_*^k$. The [three distances](../RatiSLT/SignalTV.lean) obey

$$
 d(B_0,B_p)=D+o(1),\qquad
 d(B_0,A_p)=(1-g)D+o(1),\qquad
 d(A_p,B_p)=gD+o(1).
$$

The [first maximum](../Rati/Learning/LorenzTV.lean) is attained
asymptotically at $X\le b_*^2$. The common mixture formula then
gives the other two distances. In particular $d(B_0,A_p)\to0$
if and only if $\rho/(p w^p/(p+1))\to\infty$, with $w=\sqrt{2\log U/t}$.

For [equal odds and squared loss](../RatiSLTExamples/ThreeReports.lean),
$g\to1$. The event $Z_t^2\le(\log t)/3$ separates reward and signal
shares by $2/(3\sqrt3)\approx0.3849$ in the limit, the best possible
separation. This is a statement about the distribution of records
weighted by their contribution to a mean.

Run `lake build RatiSLTExamples.ThreeReports` to check the example.
