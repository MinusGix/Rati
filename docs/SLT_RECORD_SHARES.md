# Which records carry the mean posterior risk?

In the [binary discount experiment](SLT_VANISHING.md) at zero reward,
let $Z_t$ be the standardized score. Give zero reward and the direct
model equal prior weight. Write $S$ for the posterior probability of
the direct model, $D$ for its conditional mean squared reward, and
$Y=SD$ for the posterior risk including the null.

Consider the set of records $G=\{Z_t^2\le\tfrac14\log t\}$.
The [half and eighth example](../RatiSLTExamples/RareRecords.lean)
gives

$$
P(G)\to1,\qquad
\frac{\mathbb E[S\,1_G]}{\mathbb E S}\to\frac12,\qquad
\frac{\mathbb E[Y\,1_G]}{\mathbb E Y}\to\frac18.
$$

Discarding the remaining records loses seven eighths of the mean
risk even though the fraction of records discarded tends to zero.
This also explains how two ways of averaging a model effect can
[approach opposite endpoints](SLT_MOVING_ODDS.md).
The [record selection theorem](SLT_RECORD_SELECTION.md) shows that
one eighth is the least risk share possible at half the posterior
mass and characterizes every rule attaining that limit.

## A sharp threshold for capturing the mean

In each row of the experiment take independent fair actions $A_i$
and fixed multipliers $|d_i|\le1$. Across rows no independence is
required. With $\sigma(A_i)=\pm1$ the action sign, define

$$
t=2+\sum_i d_i^2,\qquad Z_t=\frac{\sum_i d_i\sigma(A_i)}{\sqrt t}.
$$

Assume $t\to\infty$. The prior odds of the null against direct are $r:1$
with $U=\sqrt t\,r\to\infty$ and $\log U=o(t)$.
Let $M_p$ be the direct branch contribution to the posterior mean
of $|x|^p$, so $M_0=S$ and $M_2=Y$. For any fixed real $p\ge0$,
define the share of the sampling mean contributed by records in $G$,

$$
C_p(G)=\frac{\mathbb E[M_p\,1_G]}{\mathbb E M_p}.
$$

For $G_t=\{Z_t^2>B_t\}$ with $B_t\ge0$, the
[exact criterion](../RatiSLT/RareRecords.lean) is

$$
P(G_t)\to0 \iff B_t\to\infty,\qquad
C_p(G_t)\to1 \iff B_t/\log U\to0.
$$

One choice that works for every fixed $p$ is $B_t=\sqrt{\log U}$.
The sets are observable. Constructing them needs no access to
the posterior draws or to a fitted reward.

## The distribution within the contributing records

Put $J=t/\log U$. For either of the two reports

$$
X_t=\frac{Z_t^2}{2\log U}\qquad\text{or}\qquad X_t=\frac{J D}{2},
$$

the [distribution theorem](../RatiSLT/RecordCurves.lean) gives

$$
\sup_{z\in\mathbb R}
\left|C_p\{X_t\le z\}-
  \big(\max(0,\min(z,1))\big)^{(p+1)/2}\right|\to0.
$$

The [inverse theorem](../Rati/Learning/PowerCDF.lean) covers moving
thresholds. To retain fraction $b$ of the mean with $0<b<1$, the
threshold must tend to $b^{2/(p+1)}$, and this suffices. At $r=1$ and
$z=1/4$, the two powers $1/2$ and $3/2$ give the example above.

## A general simulation theorem

The mechanism extends to the [moving-atom setting](SLT_MOVING_ATOM.md).
Use a data law $P$ under the atom of mass $R$, an alternative prior
$\mu$ and likelihood ratios $F(\omega,w)=dP_w/dP$. For a nonnegative
cost $g$ vanishing at the atom, write $\nu=g\mu$. In the notation of
that setting, assume `Regular`, tests at $U$, the prior volume
exponents $(\lambda,m)$, $g\le B K^a$ for $a\ge0$, finite $\nu$
on the parameter region, and a positive leading volume constant for
$\nu$ with exponents $(\lambda+a,m)$.

Compare two experiments on records and parameters.

1. Sample a record under the null, weighting it by its posterior
   mean cost. Then draw a parameter from its cost-weighted posterior.
2. Draw a parameter from the cost-weighted prior conditional on
   $K(w)\le1/J$. Generate a record under that parameter.

The [joint event probabilities](../RatiSLT/MovingSampling.lean) differ
by $o(1)$ uniformly over all measurable events, including ones changing
with sample size. Thus either experiment gives asymptotically the
same expected payoff for any bounded decision about the pair, with a
common payoff bound. For the binary direct model, the second experiment
draws $x$ with density proportional to $|x|^p$ on
$[-\sqrt{2/J},\sqrt{2/J}]$ and then generates the actions at that reward.

The key [finite-sample identity](../RatiSLT/SpikeJoint.lean) takes
$k=R F/(R+\int F\,d\mu)$ and any parameter region $A$. For each $w$,

$$
\int |k(\omega,w)-1_A(w)F(\omega,w)|\,dP(\omega)
=\left|\int k(\omega,w)\,dP(\omega)-1_A(w)\right|.
$$

Indeed $0\le k\le F$ and $\int F(\omega,w)\,dP(\omega)=1$.
Integrating this identity against $\nu$ lifts the earlier cutoff
estimate to the joint law. Normalizing costs only a factor of two
in the [event error bound](../Rati/Learning/MassShare.lean).

## From simulated rewards to observed scores

Under each alternative in the moving ball, suppose a statistic $X_t$
estimates $J K(w)$ with error tending to zero in probability uniformly
over that ball. Then its contribution below $z$ tends to $z^{\lambda+a}$
for $0<z\le1$. The [transfer proof](../RatiSLT/SimulatedShape.lean)
bounds the simulated probability using two nearby sublevel volumes.

In the [binary application](../RatiSLT/ProbeTracking.lean) the
signal can be any $f(w)$, including a product. The discrepancy
is $K(w)=f(w)^2/2$. A [change of data law](../RatiSLT/ProbeReweight.lean)
and [finite score bounds](../RatiSLT/MovingScore.lean) show that both
reports above track $J K(w)$. Here $D$ always refers to the risk
computed using the uniform direct signal model.
Applying the power-law conclusion also requires the stated prior
volume assumptions for the particular cost.

Run `lake build RatiSLTExamples.RareRecords` for the binary examples
or `lake build RatiSLT.RecordPowers` for the general result.
