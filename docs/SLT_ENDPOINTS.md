# A diffuse prior can reverse an immediate decision forever

Take a uniform reward prior on $[-R,R]$, where $0<R\le1$. In the
[latent discount probe](SLT_VANISHING.md) the reward is $x$ and the
signal is $xy$, with a shared uniform amplitude $y\in[-1,1]$.
The posterior mean reward is **exactly zero after every record**.
The likelihood is even in $x$.

For any $\epsilon>0$ there is another diffuse prior on exactly the
same interval that changes every measurable event probability by less
than $\epsilon$. The learners agree on the marginal likelihood and
on every continuous even payoff after **each finite record**. They
can disagree as much as possible about immediate reward.

Suppose the true signal is $u\in[-1,1]$ and the probe multipliers
$d_i$ are bounded in absolute value by one and chosen predictably.
For this second prior the following statements hold almost surely.

* The posterior square cost always converges.
* If $\sum_i d_i^2=\infty$ and $R\le|u|$, the posterior square cost
  tends to $R^2$. Every value of $[-R,R]$ is a subsequential limit
  of the posterior mean reward. An immediate choice between the reward
  and a guaranteed payoff $c$ reverses infinitely often with a positive
  margin on each side exactly for $-R<c<R$.
* In that regime the set of weak limits of the reward posterior is

$$
 \{t\delta_R+(1-t)\delta_{-R}:0\le t\le1\}.
$$

  The [Lean statement](../RatiSLT/EndpointLimits.lean) uses convergence
  of integrals of every continuous test function on a common
  subsequence. All posterior rewards lie in a compact interval.
* For **every continuous payoff** $g$, the posterior mean of $g(x)$
  fails to converge exactly when

$$
 \sum_i d_i^2=\infty,\qquad R\le |u|,\qquad g(R)\ne g(-R).
$$

The modified prior is fixed before the signal and the probing plan.
There is one probability-one event per data law. The conclusions hold
simultaneously over payoffs on that event.

[`flat_perturbation`](../RatiSLTExamples/FlatReward.lean) constructs
the prior. [`adaptive_endpoint_choices` and `power_endpoint_choices`](../RatiSLTExamples/EndpointChoices.lean)
give the decision statements. For $d_i=(i+1)^{-\alpha}$, $\alpha\ge0$,
the strength condition becomes $\alpha\le1/2$. In particular, at
$R=|u|=1$ and $\alpha=1/2$, the demonstration multipliers vanish,
the signal belongs to the model support, and the posterior mean of
the reward visits neighborhoods of **both** $-1$ and $1$ infinitely often.

[Counting those choices](SLT_ENDPOINT_FREQUENCIES.md) gives a stronger
example. The proportion favoring the positive action admits every
limit in $[0,1]$, even with logarithmic Fisher weighting, while the
mean distance from previous reports to the latest one tends to zero.

## Why the construction works

Write $T_n=2+\sum_{i<n}d_i^2$. Choose a threshold $a_0<R$ so close to
$R$ that only a small prior mass is above $a_0$ in magnitude. We build
disjoint bands $a_j<|x|\le a_{j+1}$ and successive clock windows
$[T_j^-,T_j^+]$.

1. At large enough $T_j^-$ the posterior below or at $a_j$ has mass
   less than $1/(2j+2)$. [Uniform selection](../RatiSLT/UniformSelection.lean)
   covers records with different lengths, signals, and probe designs.
   We require $|S_n|\le T_n-2$ and
   $S_n^2\le3T_n\log\log T_n$ for the score at the true signal.
   These bounds eventually hold on growing histories.
2. Pick any finite $T_j^+\ge T_j^-+1$. The clock can jump by at most
   one. Up to this clock value, the posterior probability of any set
   is at most [a finite multiple](../RatiSLT/RecordBounds.lean) of
   its prior probability on controlled records. Since there is no
   mass at $R$ in magnitude, we can choose $a_{j+1}<R$ so that the
   posterior above it has mass less than $1/(2j+2)$ throughout the
   window. The window lengths can grow arbitrarily fast.
3. Given [the bands](../RatiSLT/ConcentrationBands.lean), assign
   positive sign probability $p_j\in(0,1)$ in band $j$. Retain all
   original signs below $a_0$. Reassigning a sign has [no effect on
   the magnitude](../RatiSLT/RewardSigns.lean). The error in the
   [posterior sign probability](../RatiSLT/BandSigns.lean) relative
   to $p_j$ is less than $1/(j+1)$ throughout each late window.
4. Choose a sequence $p_j$ with every point of $[0,1]$ as a limit
   point. The magnitude concentrates at $R$. [For every continuous
   payoff](../RatiSLT/SignMixture.lean), the posterior mean in a late
   window is close to $p_jg(R)+(1-p_j)g(-R)$.
   [Every growing path](../RatiSLT/BoundaryWindows.lean) with the
   score bound visits the windows in order.

## What depends on the prior

[`EndpointPrior.near`](../RatiSLT/EndpointPriors.lean) applies to
**any** probability prior on $[-1,1]$ with zero mass at its largest
magnitude $R$. It preserves every original support point and the
entire magnitude law. [The change in event probabilities](../RatiSLT/SignDistance.lean)
is bounded by the mass of the outer tail. The sign probabilities may
vary rapidly near $R$. Diffuseness by itself imposes no regularity on
the relative mass of the two signs there.
[Convergence of that relative mass](SLT_TAIL_BALANCE.md) guarantees
that all continuous reward reports settle whenever the posterior
square cost approaches the largest feasible square.

For priors with atoms below $R$, [an interior signal](SLT_REWARD_EDGE.md)
can give another source of oscillation. At $0<|u|<R$ with growing
information, a continuous payoff fails to settle exactly when the
[edge determinant](../RatiSLT/EdgeReport.lean) is nonzero. At signal
zero or finite information every [continuous payoff settles](../RatiSLT/SettledReports.lean).
[`Follows.ae_endpoint_criterion`](../RatiSLT/EndpointDecisions.lean)
combines these cases for the constructed priors.

When there **is** an atom at the maximum magnitude, the earlier
[radius theorem](SLT_COST_LIMITS.md) gives convergence in total
variation to the prior conditioned on the outermost rewards for
$R\le |u|$ and growing information. The counterexample needs the
absence of that atom. Even without the atom, the flat prior itself
shows that oscillation need not occur.

Run `lake build RatiSLTExamples.EndpointChoices` to check the example.
