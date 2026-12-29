# Can a tiny change in behavior keep reversing a reward decision?

Yes, for some reward priors. There is an exact test on the prior,
and a separate test on how the learner chooses probes.

The learner uses the [latent discount model](SLT_VANISHING.md) with
reward $x$, uniform amplitude $y$, and a single signal $xy$ throughout.
At step $i$ the probe $d_i$ is chosen using the past, with
$|d_i|\le1$. The actual conditional action log odds are $2d_i v_i$.
The true signal $v_i$ may also depend on the past.

Let $R>0$ be the largest magnitude in the support of the finite
nonzero reward prior $\mu$ restricted to $[-1,1]$. For each thin
outer tail compute its positive fraction

$$
 q(t)=\frac{\mu(x>t)}{\mu(|x|>t)},\qquad
 \ell=\liminf_{t\uparrow R}q(t),\qquad h=\limsup_{t\uparrow R}q(t).
$$

## The robustness test

Assume $\sum_i d_i^2=\infty$ almost surely when the probing rule
observes independent fair actions. For any continuous payoff $g$ the
following statements are equivalent.

1. The posterior mean of $g(x)$ settles almost surely under every
   bounded predictable approach to an outer signal as defined below.
2. It settles almost surely under **every deterministic monotone**
   approach to $+R$ from below with total change less than $\epsilon$
   and values in $(0,R)$. Here $\epsilon>0$ can be arbitrarily small.
   The same test works with the sign reversed.
3. Either $\ell=h$ or $g(R)=g(-R)$.

An outer approach in (1) allows a path-dependent limit $u$ with
$R\le |u|\le1$ and requires

$$
 \frac{\sum_{i<n}d_i^2 |v_i-u|}{\sum_{i<n}d_i^2}\longrightarrow0.
$$

It suffices that $v_i\to u$. In (1) the true signals lie in
$[-1,1]$. One full-measure event per sampling rule handles all
eligible limits. [Tail balance](SLT_TAIL_BALANCE.md) proves sufficiency.
The converse tests stability across a class of data laws. It does
not assert that each stationary signal realizes the worst case.

## A single witness for all decisions

Choose either sign $\sigma\in\{-1,1\}$ and any $\epsilon>0$. For each
prior and probing rule satisfying the assumptions, there is one
deterministic sequence $v_i=\sigma t_i$, fixed before sampling, with

$$
 0<t_i<R,\qquad t_i\uparrow R,\qquad
 \sum_{i\ge0}|v_{i+1}-v_i|=R-t_0<\epsilon.
$$

With probability one, the set of weak limits of the posterior on
reward is exactly

$$
 \{p\,\delta_R+(1-p)\,\delta_{-R}:\ell\le p\le h\}.
$$

The single witness works for all continuous payoffs. For example, if
$R=1$ and the limiting tail shares range from $0.4$ to $0.8$, the
square estimate tends to $1$ and the signed mean revisits every value
between $-0.2$ and $0.6$. A learner comparing immediate reward with
a guaranteed payoff of $0.1$ keeps taking both sides with nonzero
margins. There is no uniform bound here on how long a reversal takes.

### Why the construction works

* At an interior signal $t$ the [rank-zero response](SLT_REWARD_EDGE.md)
  occurs as a subsequential limit. It weights rewards with $|x|>t$
  by $1/|x|$. Its positive fraction differs from $q(t)$ by at most
  $1-t/R$. This bound includes atomic priors.
* Choose successively larger magnitudes approaching $R$ so these
  responses alternate toward $\ell$ and $h$. Hold the actual signal
  fixed at each magnitude for a long deterministic stage.
* After a stage starts, the ratio between its history probability
  and the stationary reference probability stays bounded by the
  reciprocal of the least likely prefix at the starting time. Every
  finite prefix has positive probability. Choose the deadline so
  the stage misses its target with probability at most $2^{-j}$.
  The learner retains every action from the earlier stages.
* By Borel–Cantelli, almost surely only finitely many stages fail.
  Thus both extremes recur. [Vanishing one-step changes](SLT_TRACKING.md)
  fill the interval between them, and the prior bounds exclude
  everything outside it.

## Why fair actions suffice

A feedback experiment defines a unique law on infinite action
streams. For two experiments with half log odds $b_i,c_i$ evaluated
on the same past, let $D=\sum_i (b_i-c_i)^2$. Reflect the second
predictor around the first at each history, using $2b_i-c_i$.
The reflected rule again defines a probability law. For every
measurable event $A$ the finite-record likelihood comparison and
Cauchy–Schwarz give

$$
 P_b(A\cap\{D\le K\})\le e^{K/2}\sqrt{P_c(A)}.
$$

The proof extends the bound from prefix events to the entire stream.
On $D<\infty$ the two laws therefore agree on null events. For fair
actions and a bounded predictable signal, $D\le\sum_i d_i^2$.
Consequently the probability that information stays finite vanishes
under one law exactly when it vanishes under the other.

## Power probes and Lean entry points

For $d_i=(i+1)^{-\alpha}$ with $\alpha\ge0$, the fair-action test
passes exactly when $\alpha\le1/2$. With faster decay, every
continuous reward report settles even under an arbitrary bounded
predictable signal. In that case the data retain only finite
information, and convergence alone gives no recovery guarantee.

| Result | Source |
| --- | --- |
| $\alpha$ threshold, signed mean, and witness on an independent stream | [DriftingReward](../RatiSLTExamples/DriftingReward.lean) |
| `drift_iff` and `from_below_iff` | [DriftStability](../RatiSLT/DriftStability.lean) |
| `sharp_tail_range` and total variation of the true signal | [BoundarySchedule](../RatiSLT/BoundarySchedule.lean) |
| Interior approximation and choice of magnitudes | [StrictTail](../RatiSLT/StrictTail.lean), [TailTargets](../RatiSLT/TailTargets.lean) |
| Deterministic deadlines and almost sure staging | [StageDeadline](../RatiSLT/StageDeadline.lean), [StagedStream](../RatiSLT/StagedStream.lean) |
| Fair-action criterion and finite-information transfer | [FairGrowth](../RatiSLT/FairGrowth.lean), [AdaptiveComparison](../RatiSLT/AdaptiveComparison.lean) |
| Existence and uniqueness of the feedback law | [CoherentStream](../RatiSLT/CoherentStream.lean), [AdaptiveStream](../RatiSLT/AdaptiveStream.lean) |
