# What is knowing the prior worth?

Take the [retained sign model](SLT_PREDICTION_VOLUME.md) with
$B_n=\sum_{i<n}N_i m_i d_i^2\to\infty$, bounded $m_i d_i^2$
and price $C_n\to\infty$. The loss for predicting $+1$ is
$C_n(1-X)^2$. For $-1$ it is $(1+X)^2$. A rule can read the
full history, randomize, and change with the sample size.
It learns under a prior if its integrated regret tends to zero.

| Who chooses the rule? | Exact condition |
| --- | --- |
| Each fixed prior can have its own rule | $C_n/\sqrt{B_n}=O(1)$ |
| One rule must learn under every fixed prior | $C_n/\sqrt{B_n}\to0$ |

The limit in the second row is still taken **separately for
each fixed prior**. Uniform convergence over priors is a third
question. For [two signs per person and mismatch $i^{-1/8}$](SLT_FIXED_PRICE_PRIORS.md)
with one new person each period, the respective conditions at price
$n^\delta$, $\delta>0$, are $\delta\le3/8$ and $\delta<3/8$.
Uniform convergence requires $\delta<1/4$. The price $n^{1/3}$
therefore allows one common rule even though the worst prior
loses all relative value.

[Prescribing the endpoint miss probability](SLT_CONFIDENCE.md) changes
both thresholds. For a miss tolerance $e^{-U_n}$ with $U_n\to\infty$,
both quantifier orders require $B_n/U_n\to\infty$ and allow prices
up to a constant times $\sqrt{B_n/U_n}$.

## Exactly at square root exposure

[Matching each Bayes rate](SLT_SHARED_RATES.md) is a stronger demand.
A countable family of contamination priors separates the two goals.
The [relative cost of adaptation](SLT_SHARED_RATES.md#the-loss-can-diverge-arbitrarily-slowly)
can diverge arbitrarily slowly even when each polynomial exponent
is attained.

[`boundary_prediction`](../RatiSLTExamples/PredictionThresholds.lean)
proves the following pair of statements at $C_n=\sqrt{B_n}$.

* Give the learner **any countable list of priors**. There is a
  single rule that learns under every member of the list.
* Give the learner **any countable list of rules**. There is a
  single fixed prior under which none of those rules learns.
  The prior can assign any prescribed probability in $(0,1)$
  to the pure population $H=\delta_1$.

In the second statement even an oracle allowed to choose a list
entry using the true prior cannot guarantee learning. Each entry
is itself a complete sequence of policies. The conclusion concerns
choosing a sequence once.

A [related example with close, equivalent priors](SLT_EQUIVALENT_PRIORS.md)
makes the cost of using the wrong rule unbounded along a single
subsequence, even though the probability of a mistake vanishes.
For positive endpoint mass, [countable adaptation](../RatiSLT/CountableAdaptation.lean)
only requires each listed prior to be learnable on its own.

[The countable arguments](../RatiSLT/CountableRules.lean) use a
[geometric mixture](../RatiSLT/CountableMixture.lean). Nonnegative
regret under each component is bounded by mixture regret divided
by its positive weight. For the first statement, optimize for
the mixture of the listed priors. For the second, if every rule
has a counterexample, mix those counterexamples. Their common
endpoint mass is preserved.

## How one rule can work

For [an arbitrary priced choice](../RatiSLT/PricedChoice.lean) with
costly loss $C_n b(w)$, let $x$ be the single zero of $b$ and
$u_n(w)$ the probability of choosing the costly action under
state $w$. Define $e_n(w)=C_n b(w)u_n(w)$. A [fixed rule](../RatiSLT/UniversalRule.lean)
learns under every fixed prior exactly when

$$
u_n(x)\to1,\quad \forall w,\ e_n(w)\to0,\quad
\exists M,\ \forall n\text{ sufficiently large},\ \forall w,\ e_n(w)\le M .
$$

The first two limits are forced by point masses. The bound is
necessary because otherwise one can give a [sequence of expensive
states](../RatiSLT/RuleExpense.lean) successively smaller weights in
one prior. Their costs can be chosen so large that regret diverges
along a subsequence. Conversely the bound gives dominated convergence.

## The general price boundary

Take an [endpoint scale](../RatiSLT/EndpointScale.lean) with
discrepancy $K$ and resolution $1/T_n$. For some $r>0$ assume
$b(w)\le L K(w)^r$, and that for every small $t>0$ there is an
alternative with $K(w)\le t$ and $b(w)\ge c t^r$ for a fixed $c>0$.
The [two thresholds](../RatiSLT/PriorThresholds.lean) then use
$C_n/T_n^r$. The lower bound for a common rule uses
[uniform contiguity](../RatiSLT/LocalContiguity.lean) on each
fixed multiple of the resolution. The sign model takes
$r=1$, $K=1-E X$, and $T_n=\sqrt{B_n}$.

[The construction](../RatiSLT/TiltRule.lean) uses a normalized
positive statistic $f_n$ with bounded inverse moment at $x$ and
$E_w f_n\le\exp(-2r T_n K(w))$. Take the costly action when
$f_n\ge a_n$. The probability of missing the endpoint goes to
zero for any positive $a_n\to0$. The integrated cost is at most

$$
\frac{C_n}{a_n}\int b(w)\exp(-2rT_n K(w))\,d\pi(w).
$$

When $C_n/T_n^r$ is bounded, the numerator tends to zero for
each prior by dominated convergence. A suitable cutoff can be
[chosen after integration](../RatiSLT/TiltLearning.lean).
When $C_n/T_n^r\to0$ the numerator is at most $L C_n/T_n^r$
for all priors, so [one cutoff](../RatiSLT/PowerEnvelope.lean)
works for every prior.

Conversely, reliable use at $x$ forces the rule to take the
costly action throughout any fixed number of resolutions from
$x$. If the price ratio stays positive along a subsequence,
increasing that number of resolutions [violates the uniform
bound on expense](../RatiSLT/PowerFloor.lean). This gives the
[countable obstruction at prescribed mass](../RatiSLT/MenuObstruction.lean).
