# What can every fixed prior learn at a growing price?

A learner chooses between two actions. At state $w$ the safe
action costs $a(w)$ and the expensive action costs $c_n b(w)$.
The price $c_n$ tends to infinity. Assume both losses are
continuous and nonnegative, and that $b$ vanishes at precisely
one state $x$ where $a(x)>0$.

For example, predicting the next signal as $+1$ costs
$c_n(1-X)^2$, and predicting $-1$ costs $(1+X)^2$. The unknown
state is the distribution of $X$ on $[-1,1]$. Only the
population concentrated at $+1$ has zero expected cost for
the expensive prediction.

Let $R_n(\pi)$ be the expected regret of the posterior optimal
action, averaged over $w\sim\pi$ and the data. The benchmark
is the better action at the true state, at the current price.

## A local criterion

Take any sequence of finite panels. At horizon $n$, panel $i$
contains $N_{ni}$ independent draws from the finite law
$p_{ni}(w)$. Panels are independent given $w$. Each draw can
be an entire record. The parameter space is compact and
admits mixtures. Assume the record probabilities are continuous
and that they and $b$ are affine under the same mixtures.

Measure distance from $x$ by triangular discrimination of
the expected counts, with $0/0=0$,

$$
J_n(w)=\sum_i N_{ni}\sum_y
\frac{(p_{ni}(x,y)-p_{ni}(w,y))^2}{p_{ni}(x,y)+p_{ni}(w,y)}.
$$

[`PricedChoice.all_priors_iff`](../RatiSLT/EndpointCriterion.lean)
proves

$$
\bigl(\forall\pi,\ R_n(\pi)\to0\bigr)
\quad\Longleftrightarrow\quad
\sup_{w:\,J_n(w)\le1} c_n b(w) = O(1).
$$

The quantifier on the left fixes a prior before taking the limit.
The condition on the right allows the worst nearby stake to
stay bounded away from zero. The experiments can change with
the horizon and need not contain previous observations.

## The role of the atom

For **any** sequence of experiments the safe action alone has
integrated regret tending to $\pi(\{x\})a(x)$. Indeed,
$(a(w)-c_n b(w))_+$ vanishes at every other fixed state and
is dominated by $a$. Thus [zero mass at the endpoint
suffices](../RatiSLT/PricedChoice.lean) even with no observations.

If the local bound fails, choose any $0<s<1$. There is one
prior with mass exactly $s$ at $x$ for which the optimal regret
approaches $s a(x)$ along an unbounded sequence of horizons.
This attains the safe-action upper bound along that sequence.

The [construction](../RatiSLT/CostlyPrior.lean) puts mass
$q_j=(1-s)2^{-j-1}$ on alternative $w_j$. Choose a late enough
horizon that a nearby alternative has enormous stakes. Mixing
it towards $x$ makes its data law arbitrarily close in total
variation while keeping $q_j(c_n b(w_j)-a(w_j))\ge s a(x)$.
[The two atoms alone](../RatiSLT/CountableChallenges.lean)
force regret at least $s a(x)(1-\mathrm{TV})$. Taking
$\mathrm{TV}\le 1/(j+1)$ gives the result.

## Why boundedness suffices

Suppose the local bound holds with constant $K>0$ and put
$g(w)=c_n b(w)/K$. Mixing along segments gives
$g(w)\le1+J_n(w)$. Convex duality and an
[exponential moment estimate](../Rati/Learning/PanelTilt.lean)
give a [single additive score](../Rati/Learning/EndpointScore.lean)
$F$ on the data satisfying

$$
E_x e^F\le1,\qquad E_w e^{-F}\le e^{(1-g(w))/4}.
$$

Use the expensive action if $F\le t$. At $x$ the probability
of a false alarm is at most $e^{-t}$. Elsewhere a mistake
from choosing the expensive action costs at most

$$
e^{t+1/4}\,c_n b(w)\exp\!\bigl(-c_n b(w)/(4K)\bigr)
$$

in expectation. For fixed $t$ this bound is
[uniformly bounded and tends to zero](../RatiSLT/EndpointMistakes.lean).
The other error is bounded by the safe action's regret.
[Integrate first](../RatiSLT/EndpointRisk.lean), then send
$t$ to infinity. Posterior optimality transfers the guarantee
to the learner for every fixed prior.

For comparison, [fixed losses and nested experiments](SLT_ACTIONS.md)
admit a single prior attaining the limiting worst risk. A growing
price removes the monotonicity used in that argument.

For [prediction under vanishing mismatch](SLT_FIXED_PRICE_PRIORS.md),
the local criterion uses the first moment. The worst risk can
depend on the second moment even at the very same horizons.

For one specified prior a [clipped posterior mean](SLT_ENDPOINT_POSTERIOR.md)
gives the integrated regret up to a vanishing error. This identity also
applies to finite experiments outside the panel model.
