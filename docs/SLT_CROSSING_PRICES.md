# Which price decisions keep reversing?

Let the true signal have magnitude $r$. The learner models the signal
as reward $x$ times a single unknown amplitude, uniform on $[-1,1]$.
Write $C_n$ for the posterior mean of $x^2$. At price $c$, deploy if
$C_n<c$. We use the [bounded adaptive discount probe](SLT_VANISHING.md)
and any finite reward prior with positive mass on $[-1,1]$.

A fixed price can have **repeated reversals at a positive margin
at most at one signal magnitude**. Both signs of the signal can give
the same reversal. An arbitrarily small prior change can make the
reversals large, even when the less frequent decision accounts for
an arbitrarily small share of logarithmic Fisher time.

## The interval test

On histories with $\sum_i d_i^2=\infty$, let $L(r)$ and $H(r)$ denote
the [lowest and highest limiting costs](SLT_COST_LIMITS.md).
They are deterministic functions of the prior and magnitude.
[`Follows.ae_cost_extrema`](../RatiSLT/DecisionInterval.lean) identifies
them with the almost-sure lower and upper limits on those histories.

[`CrossesWithMargin`](../Rati/Learning/MarginCrossing.lean) asks for
some $\epsilon>0$ such that $C_n<c-\epsilon$ infinitely often and
$C_n>c+\epsilon$ infinitely often. The same $\epsilon$ must work on
both sides. [`Follows.ae_margin_crossings`](../RatiSLT/DecisionInterval.lean)
proves that almost surely, simultaneously for every prior and price,

$$
\text{reversals at a positive margin}
\quad\Longleftrightarrow\quad
\sum_i d_i^2=\infty\ \text{ and }\ L(r)<c<H(r).
$$

At an endpoint, crossings can approach indifference. This test makes
no assertion about the number of such crossings.

## Why there is at most one magnitude

Let $R$ be the largest supported magnitude in the reward interval.
For $0<r<R$, $H(r)$ is the mean square under reciprocal weights
$1/|x|$ restricted to $|x|>r$. The mean $L(r)$ includes the entire
atom at $|x|=r$, if present. For $0<r<s<R$, passing from $H(r)$ to
$L(s)$ removes rewards with squares below $s^2$ and leaves every
remaining weight unchanged. Hence $H(r)\le L(s)$.

[The integral comparison](../RatiSLT/TailCostOrder.lean) also covers
the reciprocal prior when its total mass is finite. The
[full ordering](../RatiSLT/CostProfile.lean) handles $r=0$ with an
infinite inverse moment and $s\ge R$ by the endpoint formulas.
The open intervals $(L(r),H(r))$ are therefore disjoint. For a
fixed price the only possible magnitude is determined by the prior,
independently of how the experiment adapts to previous actions.
The ordering also lets us [recover the conditional magnitude law](SLT_COST_IDENTIFICATION.md)
from one selected cluster cost at each positive rational signal below one.

There is a [sharp quantitative bound](../RatiSLT/OscillationSum.lean)
even for a dense exceptional set. Write $C_0$ for the limiting cost at
**signal zero**. Then

$$
\sum_{r\in[0,1]}(H(r)-L(r))\le R^2-C_0.
$$

In particular, at most $(R^2-C_0)/\delta$ magnitudes have width at
least $\delta>0$.

## Recovering the deployment share from the endpoints

Fix an interior price $L<c<H$ at one magnitude $r$. Then $r^2<L$
and there is a positive atom at $r$ in magnitude. Write $M$ for the
total reciprocal weight above $r$ and $B$ for the atom's reciprocal
weight. The [boundary response](SLT_REWARD_EDGE.md) at rank $p$ is
$(MH+pBr^2)/(M+pB)$. It equals $L$ at rank one. Eliminating $M/B$
gives the rank of indifference

$$
p_c=\frac{(H-c)(L-r^2)}{(c-r^2)(H-L)}\in(0,1).
$$

[`NormalSignal.crossing_frequency`](../RatiSLT/CrossingFrequency.lean)
gives a limiting deployment share of $1-p_c$ on almost every growing
history, with weights equal to increments of $\log(8+I_n)$ for
Fisher information $I_n$. For $r=1/2$, $L=1/2$, $H=1$ and $c=3/4$,
this gives $p_c=1/4$ and a deployment share of $3/4$.
[Ordinary counts](SLT_POWER_CURVES.md) can give other results.

## When the size of the prior change goes to zero

Take $0<r<b\le1$. Give the larger reward $b$ mass $t\in(0,1)$
and reward $r$ the remaining mass. This [two-point probability
prior](../RatiSLTExamples/TwoRadii.lean) differs from the point mass
at $r$ by at most $t$ on every event. At true signal $r$,

$$
H=b^2,\qquad L=C_0=\frac{(1-t)r+tb}{(1-t)/r+t/b}.
$$

One magnitude attains the entire width bound. In fact, for any
$a\in(r^2,b^2)$, [choosing](../RatiSLTExamples/CostBands.lean)

$$
t=\frac{b(a-r^2)}{b(a-r^2)+r(b^2-a)}
$$

gives exactly the desired interval $[a,b^2]$.

Write $C_n(t)$ for the cost. [`NormalSignal.different_limits`](../RatiSLTExamples/LargeSwitches.lean)
proves on almost every growing history that

$$
\lim_{t\downarrow0}\limsup_{n\to\infty}C_n(t)=b^2,
\qquad
\limsup_{n\to\infty}\lim_{t\downarrow0}C_n(t)=r^2.
$$

The cost of each fixed record approaches $r^2$, while the long-run
width approaches $b^2-r^2$. At each fixed $c\in(r^2,b^2)$, for all
sufficiently small positive $t$, reversals still occur at a positive
margin. The limiting rejection share in logarithmic Fisher time is

$$
p_c=\frac{r(b^2-c)}{b(c-r^2)}\frac{t}{1-t}\longrightarrow0.
$$

For example, at $r=1/2$, $b=1$, $c=1/2$, this share is $t/(1-t)$
for $0<t<1/2$, even as the width approaches $3/4$.

Run `lake build RatiSLTExamples.LargeSwitches` to check the proofs.
