# Residual uncertainty and the precision of a reward report

Consider the [saturating demonstrator](SLT_RESPONSE.md) with signed reward
parameter $x$ and discount-error amplitude $y>0$. At probe $d_i=i^{-\alpha}$
its conditional log odds of action $+1$ are $2xy d_i/(1+y d_i)$. A
single pair $(x,y)$ is drawn from a prior $\nu$, then the demonstrator
generates an action stream $S$. Assume $\alpha>0$.

## How small can a useful report be?

Suppose the joint prior has a density with respect to area. The
[precision theorem](../RatiSLTExamples/RewardPrecision.lean) gives
a sharp distinction for the probability of success averaged over
the initial draw and the action history.

* **Through $1/4$** there is a sequence of finite-record reward
  estimates and a deterministic nonincreasing sequence of positive
  radii $r_n\to0$ for which coverage tends to one. The choice of
  radii can depend on the prior. The amplitude has the same property.
* **Above $1/4$** for every sequence of measurable rules $a_n$ and
  every $r_n\to0$, even using the entire stream at every $n$,

  $$
    \Pr\{|x-a_n(S)|\le r_n\}\longrightarrow0.
  $$

  The same holds for amplitude. For reward, one may report an arbitrary
  measurable set $A_n(S)$. If its expected Lebesgue length tends to
  zero, coverage still tends to zero. This allows disconnected sets
  and widths that depend on the actions.

In particular each given sequence of finite-record estimators has
probability zero of converging to the true reward above the threshold.
For integrable reward the posterior mean still converges. Almost surely
its limiting value differs from the truth. These results leave room for
useful decisions at fixed positive tolerance.
In fact [a single action](SLT_RESIDUAL_VALUE.md) can strictly improve
reward prediction even for someone given the exact product.

## Where does the limiting posterior live?

Write $\nu_t$ for the regular conditional prior given label $L=t$.
The label in the [power-schedule theorem](../RatiSLTExamples/PowerPosteriorSupport.lean)
is the vector of visible derivatives of the half log odds at zero,
through all orders $k$ satisfying $\alpha k\le1/2$. For the saturating
response, [ResidualReward](../RatiSLTExamples/ResidualReward.lean)
reduces the possibilities to this table.

| Exponent | Limiting joint posterior has the same null sets as |
| --- | --- |
| $0<\alpha\le1/4$ | The prior given $(xy,xy^2)$ |
| $1/4<\alpha\le1/2$ | The prior given $xy$ |
| $1/2<\alpha$ | The original prior |

This comparison holds for arbitrary priors. With a density, the first
row recovers the pair almost surely. In the middle row the joint limit
is carried on the curve $xy=p$ for the observed product $p$, yet **both
marginal limiting posteriors have densities**. To see why, the original
law in either $(p,x)$ or $(p,y)$ coordinates has a density. Conditioning
on $p$ preserves a density in the other coordinate almost surely. The
null-set comparison transfers it to the limiting posterior. The last
row also retains densities for both marginals.

The probabilities within a surviving class can change. The theorem
identifies exactly which events have zero probability. For each *fixed*
measurable event $A$, its posterior probability converges to the
probability given all actions. That limit is zero iff $\nu_{L}(A)=0$.
This [event result](../RatiSLT/PosteriorEvents.lean) includes events
whose boundaries have positive limiting mass. The exceptional set
for convergence can depend on $A$. The comparison of null sets at the
limit is simultaneous.

## Knowing the product in advance

For $\alpha\le1/2$ and a prior with a joint density, compare two
learners observing exactly the same actions. One starts from $\nu$.
The other also knows the true product $p$ and starts from $\nu_p$.
For almost every $p$, almost every truth given $p$, and almost every
action history at that truth, the following hold together.

1. Their joint parameter posteriors are mutually singular at every
   finite horizon. The first remains absolutely continuous with
   respect to $\nu$. The second stays on the prior-null fiber $xy=p$.
2. The two posteriors converge weakly to the same random measure.
   In the middle regime this measure still leaves uncertainty about
   both parameters.

This gives an example where weak agreement at the limit coexists with
maximal total variation distance between the learners at every finite
time. [FinitePosteriorSupport](../RatiSLT/FinitePosteriorSupport.lean)
uses only countability of the records for absolute continuity.
[PosteriorLabel](../RatiSLT/PosteriorLabel.lean) establishes the common
limit for any label recoverable from the stream and any measurable
target with a suitable weak topology.

## Proof tools

* [ConditionalExperiment](../Rati/Learning/ConditionalExperiment.lean)
  disintegrates a parameter-observation pair in either order on a
  shared label. Conditioning in advance changes only the prior. Since
  the observations recover the label, the posterior given the full
  observation is unchanged.
* [PosteriorEquivalence](../Rati/Learning/PosteriorEquivalence.lean)
  proves the null-set comparison when data laws are mutually absolutely
  continuous within each label. On that fiber the joint experiment
  is equivalent to the product of the conditional prior and a common
  reference data law. Swap the coordinates and disintegrate again.
  [PosteriorMeasureClass](../RatiSLT/PosteriorMeasureClass.lean) includes
  measurable targets and labels defined only almost everywhere.
* [SmallReports](../Rati/Learning/SmallReports.lean) proves a uniform
  small-set estimate for finite absolutely continuous measures. Apply
  it to the joint law of $(S,x)$ relative to the action marginal times
  Lebesgue measure. The reference measure of a report is its expected
  length, giving the [coverage bound](../RatiSLT/VanishingReports.lean).
* [ShrinkingPrecision](../Rati/Learning/ShrinkingPrecision.lean) chooses
  a deterministic radius from convergence in probability.
  [PosteriorPrecision](../RatiSLT/PosteriorPrecision.lean) proves that
  existence of a shrinking, asymptotically successful report is exactly
  [posterior concentration](SLT_CONTINUOUS_PRIORS.md) for a measurable
  real target. The forward construction uses a bounded invertible
  transform. The converse extracts an almost surely convergent subsequence.

Run `lake build RatiSLTExamples.RewardPrecision` for these examples
or `bash tools/check_slt.sh` for the combined axiom audit.
