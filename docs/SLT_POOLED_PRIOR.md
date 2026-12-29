# When does a particular prior learn the decision?

With [retained panels](SLT_RETAINED_PANELS.md), a fixed prior can
learn a decision that is impossible to estimate over all populations.
The right condition is a statement about **one common set** of
possible truths. Testing two independent draws from the prior can
miss the obstruction entirely.
When several actions tie, [the corresponding decision test](SLT_ACTIONS.md)
asks for one optimal action on each group of indistinguishable truths.

## Two learnable priors whose mixture fails

At time $i$ one new person supplies a single action at mismatch
$d_i=(i+1)^{-1/2}$. The sign has conditional mean $\tanh(d_i x)$
given the person's signal $x$. We keep the history. The population
mean is estimable at this critical schedule.

Draw $t$ uniformly on $[0,1]$. Half the population has signal 1
with probability $t$ and 0 otherwise. Choose one of the following
backgrounds for the other half **once**, before sampling people.

| Background | Mean $M_1$ | Second moment $M_2$ |
| --- | ---: | ---: |
| Signal 0 | $t/2$ | $t/2$ |
| Signals $-1,+1$ with equal probability | $t/2$ | $t/2+1/2$ |

Each row defines an atomless prior on populations. For either prior,
$M_2$ is the mean plus a known constant. The posterior mean learns
$M_2$ in integrated squared error.

Now give the two rows equal prior weight. Conditional on $t$ the
entire record law is identical across the rows. The odd response
of the symmetric background cancels exactly. The data can inform
us about $t$, while the posterior probability of either background
stays at one half. At every sample size the following identity holds
for the optimal Bayes squared error.

$$
R_n(M_2)=R_n(M_1+1/4)+1/16.
$$

The first term vanishes. The limiting error for the second moment
is **exactly $1/16$**. The same floor applies with arbitrarily many
new people per period if everyone supplies only one action. The
[general identity](../RatiSLT/PairedRisk.lean) holds for any
estimator and allows the gap to vary with the underlying parameter.

Two independent prior draws almost surely have different $t$, hence
different means. Almost every such pair becomes distinguishable.
The troublesome pairs have the **same** $t$ across the two rows.
They form a null set under the product prior. Removing one null
set of individual populations cannot eliminate them.

[HiddenSpread.critical](../RatiSLTExamples/HiddenSpread.lean)
combines the atomless prior, the almost-every-pair testing result,
consistency for each component and the exact risk limit.

## Criterion for one prior

Fix a prior $\pi$ and a bounded measurable real answer $g(\mu)$.
Keep independent panels with known mismatch tending to zero,
eventually positive. The following statements are equivalent.

1. The posterior mean has integrated squared error tending to zero.
2. A fresh posterior draw of the answer has integrated squared
   error tending to zero.
3. There is a measurable $G$ with $\pi(G)=1$ such that for **all**
   $\mu,\nu\in G$, agreement on all [pooled moments](SLT_RETAINED_PANELS.md#arbitrary-panel-sizes-and-record-lengths)
   implies $g(\mu)=g(\nu)$.

If the condition fails, there is a positive lower bound on the Bayes
error for the posterior mean at **every** sample size. If every order
is pooled, every bounded measurable decision is learned under each
fixed prior, including discontinuous decisions.

For continuous answers the universal condition can be tested solely
on atomless priors. If two populations have identical pooled moments
and different answers, [put uniform mass along the segment between
them](../RatiSLT/PooledDiffuse.lean). That prior has no atoms. Every
pooled moment is constant on the segment. By continuity the answer
cannot be constant on any subset of full mass.

## How the proof works

* **Sufficiency.** Restrict the graph of the measurable answer to the
  good set $G$. Approximate it from inside by compact sets whose
  omitted masses are summable. Almost every truth is eventually
  covered. On each compact piece the answer is a continuous coordinate
  determined by the estimable features. A diagonal choice of rules
  gives consistency at almost every truth. Posterior optimality then
  gives the risk statement.
* **Necessity.** Arbitrarily small integrated risks give one sequence
  along which the conditional risks tend to zero on a common set of
  full mass. Two truths with the same pooled moments have observation
  laws whose overlap stays bounded below by a positive constant
  specific to that pair. A two-point bound forces their answers to
  agree on this common set.

The argument works for general sequences of experiments with these
features and overlap bounds. See [compact exhaustion](../Rati/Math/CompactExhaustion.lean),
[estimation on a graph](../Rati/Learning/AlmostEstimation.lean),
[Bayes consistency from features](../RatiSLT/BayesFeatures.lean)
and [the retained-panel specialization](../RatiSLT/PooledPrior.lean).
