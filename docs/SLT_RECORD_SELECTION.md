# Which records should we retain?

If we keep records carrying half the expected direct posterior mass,
how much of the mean squared reward do we keep?
In the [binary experiment at zero reward](SLT_RECORD_SHARES.md) the
answer ranges from **one eighth to seven eighths** in the limit.
Every intermediate fraction is achievable by a single interval of
squared scores. Even a randomized policy using the complete action
record cannot do better at either end.

## The general tradeoff

Take $|d_i|\le1$, $t=2+\sum_i d_i^2\to\infty$, and independent fair
actions within each row. The null and direct model have prior odds
$r:1$, the direct prior is uniform on $[-1,1]$, and
$U=\sqrt t\,r\to\infty$ with $\log U=o(t)$. Write $Z_t$ for the
standardized signed score and $X=Z_t^2/(2\log U)$.
Let $M_p$ be the contribution of the direct branch to the posterior
mean of $|x|^p$. Thus $M_0=S$ is the branch probability and
$M_2=Y$ is the baseline risk. The share kept by a measurable rule
$0\le u\le1$ is

$$
C_p(u)=\frac{\mathbb E[u M_p]}{\mathbb E M_p}.
$$

Think of $u(\omega)$ as the probability of retaining record $\omega$.
The posterior has already been computed when this rule is applied.
The shares measure contributions to existing averages.
For $0\le p\le q$, set $k=(q+1)/(p+1)$. With $b=C_p(u)$,

$$
 b^k-o(1) \ \le\ C_q(u)\ \le\ 1-(1-b)^k+o(1).
$$

The [bounds](../RatiSLT/RewardLorenz.lean) are uniform over rules,
including rules that vary with sample size. Conversely, choose any
target $0\le b\le1$ and $b^k\le a\le1-(1-b)^k$. A deterministic
interval $x<X\le y$ attains $(b,a)$ up to vanishing absolute error,
uniformly over targets. The construction slides a window
$(c,c+b]$ in the limiting $p$-quantiles. Its $q$-share varies
continuously from $b^k$ to $1-(1-b)^k$ as $c$ goes from $0$ to $1-b$.

## Equality identifies the rule

Suppose $p<q$. For any moving $b\in[0,1]$, let
$T_b=1_{\{X\le b^{2/(p+1)}\}}$. Then

$$
C_p(u)-b\to0,\quad C_q(u)-b^k\to0
\quad\Longleftrightarrow\quad
C_p(|u-T_b|)\to0.
$$

The distance is weighted by $M_p$. Agreement on records of high
ordinary sampling probability alone need not suffice. Applying the
same result to $1-u$ gives the upper bound's equality condition.
Once the lower bound is attained for one pair, for every fixed $s\ge0$

$$
C_s(u)-b^{(s+1)/(p+1)}\to0.
$$

This includes $s<p$. At equal prior odds, $p=0$ and $b=1/2$, the
[example](../RatiSLTExamples/RecordSelection.lean) identifies the
unique minimizing rule up to vanishing weighted disagreement as
$Z_t^2\le \tfrac14\log t$. It keeps almost all records by ordinary
probability and just one eighth of the risk.
[Allowing a latent multiplier](SLT_THREE_MODELS.md) changes the
fraction of reward risk on those records to one half at equal odds.

## Why a score suffices

* The finite [report comparison](../Rati/Learning/OrderedReports.lean)
  needs only the likelihood ratio order of two sampling weights
  along a measurable score, expressed by cross multiplication. It
  allows ties and zero weights. In the binary experiment, folding
  positive and negative rewards gives a
  [monotone ratio of cosh factors](../RatiSLT/PosteriorOrder.lean).
  Reweight the direct prior by $|x|^p$ and compare the posterior
  means of $|x|^{q-p}$ to get the order.
* If the two weighted score distributions approach powers $P,Q$ on
  the unit interval, the [Lorenz bounds](../Rati/Learning/PowerLorenz.lean)
  and [interval construction](../Rati/Learning/LorenzRegion.lean)
  apply with exponent $Q/P$. Here the [score laws](SLT_RECORD_SHARES.md)
  give $P=(p+1)/2$ and $Q=(q+1)/2$.
* For [stability](../Rati/Learning/LorenzStability.lean), take the
  pointwise maximum and minimum of two nearly optimal rules.
  Their combined share under either weight is unchanged. Strict
  convexity of $b^k$ forces their first shares together. The
  difference is exactly the weighted mean absolute disagreement.
  Compactness makes the argument uniform up to the endpoints.

Run `lake build RatiSLTExamples.RecordSelection` for the binary results.
