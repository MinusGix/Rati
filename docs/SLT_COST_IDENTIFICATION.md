# What can cost reports reveal about the reward prior?

For each rational signal $q\in(0,1)$, observe just **one subsequential
limit** $C(q)$ of the posterior mean of the square reward. A different
subsequence may be used at each signal. Even if none of the sequences
converges, these reports uniquely determine the prior distribution of
$|x|$ conditional on $0<|x|\le1$.

The learner uses the [latent discount model](SLT_VANISHING.md) with
a single uniform amplitude on $[-1,1]$ shared across the actions of
each history. All histories use the same finite reward prior $\mu$
with $\mu([-1,1])>0$. A history at signal $q$ follows its own bounded
predictable probe plan.

## What counts as an observation

An observation is an asymptotic **posterior report by the learner**.
Knowing the signal and seeing the raw actions alone would leave
the learner's prior unspecified. The result uses countably many
known signal settings and exact cluster costs. It gives no
finite-sample error bound.
A [binary observation protocol](SLT_DECISION_STREAM.md) obtains the same
upper curve from decisions alone, tolerates reporting errors, and uses
initial choices to identify the mass at zero.

[`ae_identifies_costs`](../RatiSLT/HistoryIdentification.lean)
allows all the experiments on one probability space. The rows need
no independence from one another. On a single probability-one event,
if all rows accumulate unbounded squared probe strength, the
following hold simultaneously for every pair of finite priors.

* If each row contributes one cluster cost from the first prior,
  those values are also possible cluster costs under the second
  prior exactly when the two conditional magnitude laws agree.
* Even one common cluster cost per row therefore forces agreement
  of **all** cluster cost sets at **every** nonzero signal.
* For probability priors on $[-1,1]$ with no atom at zero,
  the [entire magnitude laws agree](../RatiSLT/CostIdentification.lean).
  The signs can still differ.

We use the [zero measure](../RatiSLT/PositiveLaw.lean) for the
conditional law if the prior gives no mass to nonzero magnitudes.

The [oscillating example](../RatiSLTExamples/OscillatingSamples.lean)
allows $d_i(q)=(i+1)^{-\alpha(q)}$ with any
$0\le\alpha(q)\le1/2$. Given any diffuse probability prior on the
reward interval, an arbitrarily small change in total variation can
ensure that **all these rows fail to converge** almost surely.
The same identification theorem still applies.

## Reconstructing the upper endpoint

Write $[L(r),H(r)]$ for the [interval of limiting costs](SLT_COST_LIMITS.md)
at magnitude $r$. For $0<r<1$,

$$
H(r)=\inf_{\substack{q\in\mathbb Q\\r<q<1}} C(q).
$$

The [ordering across signals](SLT_CROSSING_PRICES.md) gives
$H(r)\le L(q)\le C(q)\le H(q)$ whenever $r<q$. The upper cost is
[right continuous](../RatiSLT/RightCost.lean) at every positive
magnitude. Thus the [infimum](../RatiSLT/SignalSamples.lean)
works even when $L(r)<H(r)$. More generally,
[`dense_costs_iff`](../RatiSLT/DenseCosts.lean) needs a common cost
somewhere in each open subinterval of $(0,1)$. If the largest supported
magnitudes differed, a signal strictly between them would force
disjoint cost sets throughout the gap.

## Why the curve identifies the prior

All integrals below are over $[-1,1]$. Write $R$ for the largest
supported magnitude. For $0<r<R$ define the reciprocal tail $M$ and
the excess $V$ by

$$
M(r)=\int_{|x|>r}|x|^{-1}\,d\mu,\qquad
V(r)=\int \frac{(x^2-r^2)_+}{|x|}\,d\mu.
$$

The integrand is defined as zero at $x=0$. The [excess](../RatiSLT/ExcessSquare.lean)
is positive and continuous on this open range. Direct calculation and
[right differentiation](../RatiSLT/ExcessDerivative.lean) give

$$
V(r)=(H(r)-r^2)M(r),\qquad V'_+(r)=-2rM(r).
$$

A boundary atom already has zero excess when approached from the right.
No density assumption is needed. Two priors with the same upper curve
have the same right logarithmic derivative $-2r/(H(r)-r^2)$. The ratio
of their excesses is continuous and has right derivative zero, hence
is [constant](../RatiSLT/ExcessRatio.lean). Their reciprocal tails are
proportional with that same constant.

For each cutoff $\epsilon>0$ these tails determine a finite measure on
$(\epsilon,1]$. [Multiplying by the magnitude](../RatiSLT/ReciprocalTails.lean)
removes the reciprocal weighting. Letting cutoffs decrease to zero
recovers the positive magnitude measure up to one common scale.
The [converse](../RatiSLT/TailRecovery.lean) preserves every intermediate
rank response as well as both endpoints.

## What the origin adds

[`all_limits_iff`](../RatiSLT/ProfileIdentification.lean) gives the
exact condition for agreement at **all** signals. The priors must
agree on the positive conditional magnitude law and on whether
$\int |x|^{-1}\,d\mu$ is infinite, counting an atom at zero as infinite.
If both inverse moments are finite, the conditional law already fixes
the cost at zero. If both are infinite, both costs at zero vanish.
In particular the size of a positive atom at zero cannot be read
from these asymptotic costs.

Run `lake build RatiSLTExamples.OscillatingSamples` to check the proofs.
