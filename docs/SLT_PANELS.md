# How many people and how many actions?

Suppose we want the distribution of rewards in a population.
Each of $N$ independently sampled demonstrators supplies $n$ actions.
Within a record the same person supplies every action. Which resource
needs to grow?
For a scalar target see [population means](SLT_PANEL_MEANS.md),
including the sharp obstruction for mean reward.

Take the [saturating response](SLT_RESPONSE.md) with half log odds
$xy d_i/(1+y d_i)$ at $d_i=i^{-\alpha}$. Fix **any** $\alpha>0$ and
a known nonempty compact set $K$ of allowed reward and amplitude
pairs $(x,y)$ with $y\ge 0$. Allow **every** probability law on $K$.

## Answer for a continuous feature

We estimate the distribution of $f(x,y)$ in the Lévy–Prokhorov
metric, which metrizes weak convergence on separable metric spaces.
Assume $f$ is continuous and takes infinitely many values on $K$.
[RewardPanel](../RatiSLTExamples/RewardPanel.lean) proves that all
three conditions below are necessary and together sufficient.

1. $f$ takes a common value on the part of $K$ where $xy=0$.
2. The number of actions per person tends to infinity.
3. The number of independently sampled people tends to infinity.

No relative growth rate or monotonicity is required. Necessity holds
even for consistency in probability at each population separately.
Sufficiency gives **one sequence of estimators working uniformly over
all populations**, including populations with atoms. See
`reward_panel_iff` and `reward_panel_uniform_iff`.

* With $y>0$ everywhere, we can recover the reward distribution,
  including any mass at zero. The same guarantee for the joint law
  holds away from the axes. These positive results also cover finite
  parameter sets.
* With $y=0$ allowed, two different rewards on that axis give
  identical action records. Their point masses already witness failure
  of reward recovery. The joint law of $(xy,xy^2)$ remains learnable.
* For $\alpha>1/2$ one indefinitely observed person need not reveal
  even the sign of their reward. Independent replication changes the
  question. [Population identification](SLT_POPULATION.md) uses small
  differences in the probabilities of particular finite records.

Weak convergence by itself gives no guarantee for exact atom masses
or other discontinuous functionals. For instance, estimates can put
mass at numbers converging to zero without ever putting it at zero.

## Why a fixed precision takes only finitely long records

[Panel](../Rati/Learning/Panel.lean) treats a general compact family
of experiments with consistent truncations and continuous finite
record probabilities. Write $A_k(\mu)$ for the record law at length
$k$. Fix a continuous target $F$ determined by the family of all
record laws and a tolerance $\varepsilon>0$.

The pairs of populations whose targets are separated by at least
$\varepsilon$ form a compact set. Every such pair differs in some
finite record law. A finite cover and truncation give a common $k$
and $r\in(0,1]$ such that a separation of $\varepsilon$ forces a
supremum norm difference of at least $2r$ in those probabilities.

Truncate each record to $k$, form the empirical frequencies and choose
a population minimizing the supremum norm distance to them. Report
its target. If the true frequencies are within $r$ of the empirical
ones, the target error is below $\varepsilon$. For $n\ge k$ and
$N>0$, `IdentifiedAlong.exponential` bounds the probability of
failure for binary records by

$$
        2^{k+1}\exp(-Nr^2/4).
$$

[PanelConsistency](../Rati/Learning/PanelConsistency.lean) combines
these fixed-precision estimators into one sequence.
[WeakPanel](../RatiSLT/WeakPanel.lean) supplies the compactness and
continuity for population laws. It also proves the feature criterion
by taking images of compact sets under the identifying label.

The compactness proof does not give numerical values of $k$ or $r$.
They may depend badly on the decay power and the desired precision.
The fit uses a mathematical minimizer and makes no computational
efficiency claim.

## Why one resource cannot replace the other

[PanelLimits](../Rati/Learning/PanelLimits.lean) proves two
obstructions using the same experiment throughout.

* **Too few people.** For populations $\mu,\nu$ with target distance
  at least $2\varepsilon$, the sum of the two failure probabilities is
  at least $(1-\mathrm{TV}(A_n(\mu),A_n(\nu)))^N$. For any nonconstant
  target, mix two populations with different answers in equal parts.
  The mixture has a different answer from at least one parent and
  shares at least half its record mass with that parent, at every
  horizon. Thus the sum is at least $2^{-N}$ for a fixed tolerance.
* **Too few actions.** [LawRank](../RatiSLT/LawRank.lean) proves
  that the law of one finite record identifies a population exactly
  when the conditional probability vectors are linearly independent.
  A dependence splits into two disjoint finite populations with the
  same record law. [PopulationPanel](../RatiSLT/PopulationPanel.lean)
  applies this on a countable subset with distinct feature values.
  Every fixed horizon leaves some such pair indistinguishable for
  all panel sizes.

For features with finite range, the second obstruction need not apply.
The general criterion `Panel.uniform_iff` uses the horizons eventually
available along the schedule. Only these horizons need jointly
identify the target.

With [one bit per person](SLT_ONE_BIT.md), the same threshold holds
provided the number of available binary questions grows. Even an
arbitrarily sparse but growing subset of the panel suffices. For
[unreliable reports](SLT_LINKS.md) the sum of strengths replaces
the number of people.

Run `lake build RatiSLTExamples.RewardPanel` to check the application
or `bash tools/check_slt.sh` to include the combined axiom audit.
