# A small cost asymmetry doubles the required record length

Choose a prediction $a\in\{-1,+1\}$ for a new person's signal $x$.
Charge $(x-a)^2$ for a negative prediction and $c(x-a)^2$ for a
positive one, where $c>0$. The objective is to minimize expected
loss under the population. Regret compares our action with the best
action of someone who knows the population but has yet to see the
new person's signal.

Use [retained panels](SLT_RETAINED_PANELS.md). In each period $i$
one new person supplies $m$ independent signs given their signal,
each with mean $\tanh(d_i x)$. The mismatch $d_i=(i+1)^{-\alpha}$
vanishes with $\alpha>0$. The signals are drawn independently from
the same unknown distribution on $[-1,1]$.

| Penalty | Necessary and sufficient for uniformly vanishing expected regret |
| --- | --- |
| $c=1$ | $m\ge1$ and $\alpha\le1/2$ |
| Any fixed $c\ne1$ | $m\ge2$ and $\alpha\le1/4$ |

The endpoints count. For instance, at $\alpha=1/3$, doubling the
penalty on positive predictions or raising it by a millionth has
the same effect on consistency. No fixed record length suffices.
The **size** of the remaining regret depends on the change.

[Which bit to keep](SLT_TABLE_DECISIONS.md) depends on the task.
With two signs per person, saving only the first sign handles equal
costs throughout the attainable range. Saving whether both were
positive also covers every attainable unequal-cost prediction.

When only the current replies are available, [the time at which we learn the price](SLT_PRICE_QUESTIONS.md) changes how many questions we must prepare. A single specified price can also force the required precision of the private random draw.

## Why the threshold moves

Write $M_j=\mathbb E_\mu[x^j]$. With utility equal to negative loss,
the payoff of $+1$ minus the payoff of $-1$ is

$$
G_c(\mu)=2(1+c)M_1-(c-1)(1+M_2).
$$

The two predictions each win strictly at one endpoint population.
The [essential action theorem](SLT_ACTIONS.md#expected-utility-has-a-stronger-criterion)
therefore requires learning the entire gap for uniform success.
Its linear coefficient is always nonzero. Its quadratic coefficient
vanishes precisely at equal costs. For arbitrary vanishing schedules
this gives the exact test

$$
\text{pool order }1\quad\text{and}\quad(c=1\ \text{or pool order }2).
$$

See [`SignPrediction.threshold`](../RatiSLTExamples/AsymmetricPrediction.lean).
This also characterizes pointwise learnability over all truths and
success under every prior. A specific prior may allow more.

With equal costs, the gap is $4M_1$. One sign per person can be
enough even though the expected payoff of either action and the
informed maximum are all impossible to estimate consistently over
all populations. Compare a population entirely at zero with a fair
mixture at $\pm1$. Every single sign is fair in both cases, at any
mismatch. Both actions earn $-1$ in the first population and $-2$
in the second. See [`value_hidden`](../RatiSLTExamples/PredictionFloor.lean).

## How much does the asymmetry cost?

Let $R_n(c)$ be the supremum, over priors on populations, of optimal
Bayes regret after $n$ periods. The decision maker knows the prior.
The sequence decreases, and [one fixed prior](../RatiSLT/PooledWorst.lean)
attains its limiting value $R_\infty(c)$. The prior may depend on $c$.

Suppose that each person supplies just **one sign** and that the
mean is learnable. Any number of new people per period is allowed.
Set $\delta=|c-1|$ and $t=3\delta/(4(1+c)-\delta)$. Then

$$
\frac{\delta(1-t)}4\le R_\infty(c)\le\frac{\delta}4,
\qquad
\lim_{c\to1,\ c\ne1}\frac{R_\infty(c)}{|c-1|}=\frac14 .
$$

The lower bound already holds at every finite horizon. Choose a
shared atom of mass $t$ at $+1$ for $c\ge1$ and at $-1$ otherwise.
Put the rest of the population at zero in one world and equally at
$\pm1$ in the other. Both worlds have the same data law. The two
payoff gaps are opposite and each has magnitude $\delta(1-t)/2$.
With equal prior weights **every rule** incurs exactly half this
amount. See [`irreducible`](../RatiSLTExamples/PredictionFloor.lean).

For the upper bound, fixing the mean puts $G_c$ in an interval of
width $\delta$ since $0\le M_2\le1$. If the interval crosses zero
and has endpoints $-b,a$, choose $+1$ with probability $a/(a+b)$.
The largest regret is at most $ab/(a+b)\le(a+b)/4$. Otherwise a
constant action suffices. [The general bound](../RatiSLT/BinaryActionBounds.lean)
accounts for error in the estimator of the mean. A deterministic
posterior optimizer matches or improves this lottery's average risk
under its specified prior.

[`price_slope`](../RatiSLTExamples/PredictionPrice.lean) takes the
large-sample limit first. It gives a first-order result near equality.
The bounds can differ at fixed unequal costs. The quantity being
bounded is the worst Bayes regret over priors, with no claim that a
single deterministic prior-independent rule attains it.

[Costs approaching equality as the data arrive](SLT_MOVING_COST.md)
give a joint limit and a finite bound that includes sampling error.
