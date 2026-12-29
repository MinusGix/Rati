# Exactly when the inferred square reward keeps oscillating

Let the true signal $u\in[-1,1]$ generate the [binary discount
probe](SLT_VANISHING.md) with bounded, possibly adaptive multipliers
$d_i$. The learner models signal $xy$ with one independent, uniform
amplitude $y\in[-1,1]$ shared across the entire history. Take a finite
reward prior $\mu$ with positive mass on $U=[-1,1]$. All prior masses
below refer to the restriction to $U$. Write $C_n$ for the posterior
mean of $x^2$, and $r=|u|$.

[`Follows.ae_cost_unsettled`](../RatiSLT/CostLimits.lean) gives this
almost-sure equivalence, **simultaneously for all such priors**.

$$
C_n\text{ has no limit}
\quad\Longleftrightarrow\quad
\sum_i d_i^2=\infty,\quad r>0,\quad
\mu(|x|=r)>0,\quad \mu(|x|>r)>0.
$$

All four conditions on the right are required. An atom at the largest
supported magnitude cannot by itself sustain oscillations. If the prior
gives mass to both $1/2$ and $1$, the only exceptional signals are
$\pm1/2$. With only the first magnitude the cost is always $1/4$.

## All limiting costs

Let $R$ be the [maximum of $|x|$ on the support of the restricted
prior](../RatiSLT/PriorRadius.lean). On histories with diverging
squared probes, `Follows.ae_cost_limits` gives every subsequential
limit, including when the prior rules out the true signal.

| Signal | Set of subsequential limits |
| --- | --- |
| $u=0$ | One value, $\int_U |x|\,d\mu / \int_U |x|^{-1}\,d\mu$, interpreted as zero for infinite denominator |
| $0<r<R$ | $[f(1),f(0)]$ for the [edge cost response](SLT_REWARD_EDGE.md) $f$ |
| $0<r$ and $R\le r$ | The singleton $\{R^2\}$ |

The middle interval collapses to a point precisely when $\mu(|x|=r)=0$.
The first row uses the [inverse-mass theorem](SLT_REWARD_SUPPORT.md).
When $\sum_i d_i^2<\infty$, the [finite-information posterior](SLT_FINITE_HISTORY.md)
gives a single, generally history-dependent limit for every signal.

For $R\le r$ the [selection proof](../RatiSLT/RewardRadius.lean)
also applies to any continuous payoff that has the same value at
every supported reward of magnitude $R$. If $\mu(|x|=R)>0$, the full
reward posterior converges in total variation to the prior conditioned
on $|x|=R$. The posterior odds of $R$ against $-R$ are exactly their
prior odds whenever both atoms are present. Without an atom, concentration
of the magnitude alone leaves the distribution of signs undetermined.
[Every mixture of the two extreme signs](SLT_ENDPOINTS.md) can occur
on one history even for a diffuse prior arbitrarily close to uniform.

## A dense exceptional set from an arbitrarily small change

For a fixed prior the [exceptional magnitudes](../RatiSLT/ExceptionalRadii.lean)
are countable. Consequently, if the true signal comes from a diffuse
law, almost every admissible signal gives almost-sure convergence for
any bounded plan. A diffuse reward prior gives convergence for **each**
fixed signal.

Conversely, fix $R\in[0,1]$. [`realizable_iff`](../RatiSLTExamples/UnstablePriors.lean)
shows that **any countable subset of $(0,R)$** can be the entire set of
exceptional magnitudes. [Enumerate the set together with $R$](../RatiSLTExamples/PrescribedRadii.lean),
and give index $j\ge0$ weight $2^{-j-1}$. Repeated entries are allowed.
The top atom supplies outer mass for every other entry.

For any diffuse probability prior on $U$ and any $\epsilon>0$,
[`prescribe_near`](../RatiSLTExamples/UnstablePriors.lean) mixes in this
construction with $R=1$ and a fraction smaller than $\epsilon$.
The [mixture](../RatiSLT/PriorContamination.lean) changes every event
probability by at most that fraction. If the original prior had full
support on $U$, the new one has exactly the same support.

In particular, `rational_exceptions` gives one arbitrarily close prior
for which, under $d_i=(i+1)^{-\alpha}$, $\alpha\ge0$, the cost has no
limit almost surely exactly when

$$
\alpha\le1/2,\qquad 0<|u|<1,\qquad |u|\in\mathbb Q.
$$

The prior is fixed before the signal and schedule. The probability-one
event is for each fixed data-generating law. The [total width of the
oscillations](SLT_CROSSING_PRICES.md) is at most $R^2$ minus the
limiting cost at zero signal. Only finitely many magnitudes can have
oscillations larger than any fixed positive threshold.
Even if every rational signal is exceptional, [one subsequential cost
per such signal](SLT_COST_IDENTIFICATION.md) identifies the conditional
law of the positive reward magnitude.

## Why a misspecified learner selects the largest magnitude

1. [Likelihood separation](../RatiSLT/SignalSeparation.lean) holds
   uniformly for two candidate signals on the same side of $u$.
   If the better candidate lies at least $\delta$ closer, the worse
   likelihood is eventually at most
   $\exp(-\kappa\delta^2\sum_{i<n}d_i^2/2)$ times the better one.
   The score at the truth is sublinear in squared strength.
2. For $0\le a<b\le r$, every reward of magnitude at least $b$ can
   produce the interval from $(a+b)/2$ to $b$ with the sign of $u$.
   [Integrating over this interval](../RatiSLT/RadialSelection.lean)
   uniformly suppresses every magnitude at most $a$, including zero.
3. [`SelectsMaximum.payoff`](../RatiSLT/PosteriorSelection.lean)
   turns likelihood separation on a compact prior support into
   convergence for continuous payoffs constant on the maximizing set.
   No atom at a maximizer is needed.
4. For the [total variation result](../RatiSLT/RadiusAtom.lean),
   divide the amplitude-integrated likelihood by its value at $R$.
   This ratio goes to zero strictly inside the radius and equals
   one on the outermost shell. Nested signal intervals bound it by
   two on the outer half. Separation handles the inner half.
   Positive mass at $R$ keeps the limiting denominator positive.

Run `lake build RatiSLTExamples.UnstablePriors` to check the full chain.
