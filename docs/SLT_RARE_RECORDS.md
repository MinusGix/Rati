# How can rare demonstrations dominate the mean?

Take $n$ fresh pairs of independent actions in the
[shaped MDP](SLT_IRRATIONALITY.md). In a pair, give the demonstrator two
normalized discount mismatches

$$
\frac{n^{-\alpha}y+n^{-\beta}}{2},\qquad
\frac{n^{-\alpha}y-n^{-\beta}}{2}.
$$

The actual discount is $1/2$ minus one quarter of the mismatch. An action
has log odds $2x$ times its mismatch. The unknown reward coefficient $x$
and shared bias $y$ have independent uniform priors on $[-1,1]$. Both
discounts approach $1/2$ uniformly over $y$ when $\alpha,\beta>0$.

Consider $0<\alpha<\beta<1/2$. The adjustment that switches sign vanishes
faster than the common loading. The reward is still estimable at **every**
fixed truth. Three ways of measuring posterior squared error have three
different orders. Write $q=1-2\beta$.

| Quantity | Order | At $\alpha=1/8,\ \beta=1/4$ |
| --- | --- | --- |
| Typical posterior mean $X=\mathbb E[x^2\mid\text{record}]$ at true reward zero | $\Theta_P(1/(n^q\log n))$ | $1/(\sqrt n\log n)$ |
| Mean $\mathbb E_0 X$ over records at true reward zero | $\Theta(\log\log n/(n^q\log n))$ | $\log\log n/(\sqrt n\log n)$ |
| Mean squared error of a posterior draw, with the truth itself drawn from the prior | $\Theta(1/n^q)$ | $1/\sqrt n$ |

The [Lean example](../RatiSLTExamples/UnequalPairs.lean) proves all three
orders. It also proves that $X/\mathbb E_0 X$ tends to zero in probability
**exactly when** $\alpha<\beta<1/2$ among nonnegative exponents. Thus a
typical run can systematically understate the cost across repeated runs.
All three rows use the same likelihood and prior. At zero the data always
consist of independent fair actions.

## A finite-design theorem

For any fixed finite design with mismatch $b_i+a_i y$ and
$|a_i|+|b_i|\le1$, use the [information scales](SLT_INTERVENTIONS.md)

$$
A=2+\sum_i a_i^2,\quad m=\frac{\sum_i a_i b_i}{A},\quad
T=2+\sum_i b_i^2-A m^2,\quad
D=A\max(|m|-1,0)^2,\quad d=T+D.
$$

The penalty $D$ is positive if the best cancelling bias $-m$ lies outside
the prior. Define

$$
L=\log(2+A/d),\qquad H=\log(8L),\qquad d_* = 2+d/H+D.
$$

The orders of interest at zero are

$$
X=\Theta_P(r),\qquad r=\frac{1}{d L},\qquad
\mathbb E_0 X\asymp r_*=\frac{1}{d_* L}.
$$

The [mean theorem](../RatiSLT/InterventionMean.lean) gives two positive
universal constants bounding the mean above and below by multiples of
$r_*$ for **every** design. The [typical bounds](../RatiSLT/InterventionPosterior.lean)
allow the constants to depend on confidence. The offsets keep the scales
positive even for an empty experiment. They do not specify leading
constants for the actual cost.

The exact identity for the two deterministic scales is

$$
\frac{r}{r_*}=\frac{2+D}{d}+\frac{1}{H}.
$$

Consequently, for an arbitrary sequence of rows, the following are
[equivalent](../RatiSLT/InterventionGap.lean).

* $\mathbb E_0 X/r\to\infty$.
* $X/\mathbb E_0 X\to0$ in probability.
* $A/d\to\infty$ and $(2+D)/d\to0$.

The large loading creates a wide range of plausible reward magnitudes.
For the mean to separate, the minimum information must also grow and
the boundary penalty must be negligible relative to it. This excludes
both the pure product experiment with bounded $d$ and the equal-strength
sign reversal with $A=d$.

For the unequal pairs above, $m=0$, $d=T=2+n^{1-2\beta}/2$ and
$A=2+n^{1-2\alpha}/2$. The [polynomial-scale results](../RatiSLT/InterventionPowers.lean)
give $L\sim 2(\beta-\alpha)\log n$ and $H\sim\log\log n$ when
$\alpha<\beta<1/2$. These yield the three rows of the table.

## Which records matter?

Put $E_n=\{X_n\ge\sqrt{r_n\,\mathbb E_0 X_n}\}$. In the separation regime,

$$
\mathbb P_0(E_n)\to0,\qquad
\frac{\mathbb E_0[X_n\mathbf 1_{E_n}]}{\mathbb E_0 X_n}\to1.
$$

This [argument](../RatiSLT/RareEvents.lean) works for any measurable
nonnegative statistic with a positive mean and a positive typical scale
that is little-o of the mean. The threshold lies far above the typical
scale, so the event becomes rare. The entire contribution of its
complement is bounded by the threshold itself. Neither assertion needs
independence across sample sizes.

## Why the extra logarithm appears

Let $w=(x,y)$, let $p_w(a)$ be the probability of record $a$, and write
$p_0$ for the fair law. Set $Z(a)=\int p_w(a)/p_0(a)\,dw$ on the square,
using ordinary area. The prior normalization cancels out. The
[change of measure](../RatiSLT/InterventionEvidence.lean) gives

$$
\mathbb E_0 X=\int x^2 f(w)\,dw,\qquad
f(w)=\mathbb E_{a\sim p_w}[1/Z(a)].
$$

A record that looks exceptional under $p_0$ may be typical under $p_w$.
This identity lets us average under the latter law. The relevant
quadratic forms are

$$
K(w)=(T+A(y+m)^2)x^2,\qquad
Q(w)=(2+d/H+A(y+m)^2)x^2.
$$

1. The ordinary evidence scale is $V=L/\sqrt{d+A}$. For the loading
   score $S$, comparing [two nearby bias values](../RatiSLT/ShiftedSlices.lean)
   bounds $Z$ below by a constant times
   $V\exp(|S|/(32\sqrt{d+A}))$. The reward score cannot cancel the
   loading score at both values. A [fourth moment](../RatiSLT/ProjectionTails.lean)
   of the centered score under $p_w$ then gives the
   [upper bound](../RatiSLT/InterventionDensityUpper.lean)
   $f(w)\lesssim 1/(V(1+Q(w))^2)$ in $K\le M H$ for fixed large $M$.
   A [uniform exponential moment](../RatiSLT/InterventionTails.lean)
   controls the remaining integral.
2. For the [lower bound](../RatiSLT/InterventionDensityLower.lean),
   consider $Q(w)$ smaller than a fixed positive constant. Under $p_w$,
   with probability at least $1/2$, the loading score divided by
   $\sqrt A$ is bounded and the residual score $R$ divided by $\sqrt T$
   is at most of order $\sqrt H$ in absolute value. Split the evidence
   integral according to $Rx\le1$ or $Rx>1$. On the second part,
   $1\le R^2x^2$ makes a second-moment bound available. Relative to
   ordinary evidence, the weighted integral gains a factor $1/L$
   after multiplying by $T$. This pays for growth up to
   $\exp(H)=8L$. Thus $Z\lesssim V$ on these records, giving
   $f(w)\gtrsim1/V$ throughout the small $Q$ region.
3. [Integrating both envelopes](../RatiSLT/WeightedSlices.lean) against
   $x^2$ gives order $1/(V d_*\sqrt{d_*+A})$. The
   [scale comparison](../RatiSLT/InterventionMeanScale.lean)
   reduces this to $1/(d_*L)$.

The bounds concern posterior draws and the squared reward decision.
They do not determine the fixed-truth risk of the posterior mean of $x$,
or the rates for arbitrary adaptive two-column designs.

## Reproducing the result

Run `lake build RatiSLTExamples.UnequalPairs` for the example and
`bash tools/check_slt.sh` for the combined library and axiom check.
The main declarations under `Rati.SLT.DiscountProbe.Intervention` are
`expectedCost_sharp`, `mean_gap_iff`, `rare_records`, `freshPair_mean`,
`freshPair_typical`, `freshPair_prior_error` and `freshPair_relative_iff`.
