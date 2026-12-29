# Which action would the learner take?

In the [discount experiment](SLT_IRRATIONALITY.md), potential shaping
preserves regret at the original discount. Suppose instead that the
learner gets to choose one action and receives only its immediate
reward. The gap between the positive and negative actions is $4x$
in either state. [The example](../RatiSLTExamples/SignedTransfer.lean)
derives this from `MDP.expectedReward` and takes its posterior mean.

Two questions now have different answers.

* How often would the learner deploy when the price of safety is
  compared with the posterior mean of $x^2$?
* Among the times it would deploy, how often would the direct learner
  prefer the negative action?

For instance, a subsequence of prefixes can have deployment shares
approaching 25% at one positive threshold and 75% at a higher one,
for both models. Along **the same subsequence**, the negative action
can be preferred on 90% of the deployment times in each case. We
could have chosen any other percentage. These are simultaneous
comparisons of rules on the observed data. No choices are fed back
into the demonstrator's action law.

## Preferences on a finite record

Write $S=\sum_j d_j \sigma_j$ for the raw score. Give the reward
a prior with positive continuous density $w$ on $[-1,1]$ satisfying

$$
w(x)/w(-x)=\exp(-2 b x).
$$

This includes a symmetric density multiplied by $\exp(-bx)$.
The direct model observes the signal $x$ and the latent model observes
$xy$, where $y$ is independent and uniform on $[-1,1]$. Under both
models, each signal is multiplied by the known probe $d_j$.

| Model | Posterior density ratio at $x,-x$ | Sign of expected gap |
|---|---|---|
| Direct | $\exp(2(S-b)x)$ | $\operatorname{sign}(S-b)$ |
| Latent | $\exp(-2bx)$ | $\operatorname{sign}(-b)$ |

[Pairing $x$ with $-x$](../RatiSLT/Preference.lean) proves the sign
claim, including ties. The direct likelihood contributes the score
because the cosh factors are even. The latent likelihood averaged over
$y$ is even in $x$. In particular the uniform latent learner is always
indifferent about direction, even when it learns the magnitude.
The table applies for every record, including records of adaptive probes.
For [more general priors](SLT_IMBALANCE.md), equal prior mass on
both signs can still lead to a strict preference on every record.

## A common curve for three decisions

Take the fair action law at signal zero. Fix any bounded predictable
plan. The following results hold almost surely on paths where
$j d_j^2$ is eventually bounded above and bounded away from zero.
[Critical decay](../RatiSLTExamples/SignedTransfer.lean) takes
$d_j=1/\sqrt j$. Fractions use the first $n$ prefixes of lengths
$0,\ldots,n-1$, equally weighted.

Vary $b$ in the prior $\exp(-bx)$ for the direct one-step decision.
For **both** squared-cost decisions keep the uniform priors and use
the [prices near zero](SLT_ORIGIN.md#matching-nearby-prices) indexed
by $r$. The limiting fractions on one subsequence are exactly

| Decision | Limiting fraction |
|---|---|
| Direct learner takes the negative action at slope $b$ | $F(b)$ |
| Direct learner deploys at threshold $r$ | $G(r)$ |
| Latent learner deploys at threshold $r$ | $G(r)$ |

where

$$
G(r)=F(\sqrt r)-F(-\sqrt r) \quad (r>0),\qquad
G(r)=0 \quad (r\le 0).
$$

For pointwise convergence, $F$ can be **any** nondecreasing
function into $[0,1]$, with either tail unconstrained. Even the
values at jumps can be prescribed subject to monotonicity. For
uniform convergence over all slopes and thresholds, $F$ must also be
continuous and have tails 0 and 1. Both classifications allow arbitrary
choices at indifference. See [`transfer_curves` and `uniform_transfer`](../RatiSLT/TransferSign.lean).

The proof uses [prefix support](SLT_CURVES.md#how-the-proof-works)
to realize a score curve. Squared-cost decisions are close in
frequency to $S^2<r$. For $r>0$ the exact event is
$-\sqrt r<S<\sqrt r$. [Vanishing mass at every fixed level](../RatiSLT/OriginDecisions.lean)
justifies [subtracting the two empirical fractions](../Rati/Learning/SquareCurve.lean)
even at jumps of the limit.

## What remains free when deployment is fixed?

The [possible deployment curves](../RatiSLT/OriginCurves.lean) are
exactly the nondecreasing $G:\mathbb R\to[0,1]$ with $G(0)=0$.
For uniform limits add continuity and the tail condition at $+\infty$.
For two different thresholds $r,s$, disagreement including ties
[vanishes exactly when](../RatiSLT/OriginMatching.lean) their positive
parts coincide. Otherwise one direction of strict disagreement has
every subsequential fraction in $[0,1]$. The reverse direction
eventually disappears.

Given any pointwise deployment curve $G$ and any $p\in[0,1]$, take

$$
F(b)=
\begin{cases}
p(1-G(b^2)), & b\le 0,\\
p+(1-p)G(b^2), & b>0.
\end{cases}
$$

This [constructs a signed curve](../Rati/Learning/SplitCurve.lean)
with $F(0)=p$. For either deployment rule, the limiting share of
prefixes with both deployment and the negative action at $b=0$
is $pG(r)$. Thus whenever $G(r)>0$, the conditional fraction tends
to $p$. The [subsequence works for all tie policies](../RatiSLT/TransferSplit.lean)
and all fixed thresholds simultaneously. This describes possible long
prefixes on one history. It gives no bound on the waiting time and
makes no claim of stochastic independence.
