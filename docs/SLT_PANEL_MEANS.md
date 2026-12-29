# Learning a population mean by scoring records

A learner wants the mean reward, or more generally

$$
                 m(\mu)=\int_K g(w)\,d\mu(w).
$$

Suppose the parameter space $K$ is compact metric, the score of
interest $g$ is continuous, and the probabilities of all finite
records are continuous in the parameter. The population $\mu$ can
be **any** probability distribution on $K$. Each of $N$ people
supplies a record of length $n$ as in [independent panels](SLT_PANELS.md).

## One table per design suffices

For every nonconstant $g$, [PanelScores](../RatiSLT/PanelScores.lean)
proves that if any sequence of estimators is consistent at every
population, there are tables $t_i$ giving **uniform** consistency
by taking a simple sample average at each stage $i$.

$$
      \widehat m_i=\frac1{N_i}\sum_{j=1}^{N_i} t_i(A_{ij}).
$$

Each person gets the same table. It is chosen before seeing the panel.
It can assign negative scores or values outside the target interval.
No fitting of an entire population is needed to evaluate the estimator.

There are two useful versions of the criterion. Write $P_k(w)$ for
the conditional law of one record and $A_k(\mu)=\int P_k(w)\,d\mu(w)$
for its population law.

* **Fixed length.** [PopulationMean](../RatiSLT/PopulationMean.lean)
  proves that $A_k(\mu)$ determines $m(\mu)$ exactly when some table
  is unbiased for every individual,
  $\mathbb E_{P_k(w)}t=g(w)$ for all $w$. Equivalently, $g$ belongs
  to the linear span of the record probabilities at length $k$.
* **Growing lengths.** [ScoreCriterion](../RatiSLT/ScoreCriterion.lean)
  proves the corresponding uniform approximation theorem. For
  every $\varepsilon>0$ one needs some $k$ and table with
  $|\mathbb E_{P_k(w)}t-g(w)|<\varepsilon$ for all $w$. One may
  use only lengths eventually available along the schedule.

For a nonconstant mean, panel size must diverge. Given that, the
second criterion is necessary and sufficient. Equivalently, all
lengths jointly identify the mean and the schedule eventually exceeds
every $k$ for which an unbiased table is impossible. In particular,
a single short length appearing infinitely often can prevent consistency.

## Mean reward presents a real obstruction

In the [saturating response](SLT_RESPONSE.md) take any $\alpha>0$ and
a known compact set $K$ of reward–amplitude pairs $(x,y)$ with
nonnegative amplitude. The only obstruction from knowing all record
laws is still the zero-product class. A continuous $g$ must be constant
there, exactly as for [recovering its distribution](SLT_PANELS.md).

Now take $y>0$ throughout $K$ and suppose some fixed amplitude
$y_0$ occurs with infinitely many distinct rewards. For **mean reward
alone**, consistency is possible exactly when $n_i$ and $N_i$ both
tend to infinity. This includes a known positive amplitude and a
whole reward interval.

[MeanReward](../RatiSLTExamples/MeanReward.lean) proves this by
extending the expected score at fixed amplitude to all real rewards.
For a fixed length, it is a finite combination of products of
logistic probabilities and hence real analytic. It is bounded by
the largest table entry. Agreement with $x$ on an infinite bounded
slice would force agreement on the entire real line by the identity
theorem. The same obstruction holds for any target that extends on
the slice to a real analytic function unbounded above, including
positive integer powers of reward.

The result concerns an **unknown mixing distribution**. A single
known-amplitude parameter common to everyone would be a different
problem. One can invert a strictly monotone choice probability, but
its population average does not generally give the mean reward.

## Two known rewards

Suppose the rewards are $x<z$ with known amplitude $y>0$ and unknown
mixing proportion. Let $p_x,p_z$ be the respective probabilities of
a positive first action. The first probe has unit strength, independent
of the decay exponent. With $B$ the indicator of this action, use

$$
        t=x+R(B-p_x), \qquad R=\frac{z-x}{p_z-p_x}.
$$

[TwoRewards](../RatiSLTExamples/TwoRewards.lean) proves this table
is unbiased and has width $R$. For every mixture the sample average
satisfies

$$
   \Pr(|\widehat m-m|\ge\varepsilon)
          \le 2\exp\big(-2 N(\varepsilon/R)^2\big).
$$

In general, if the score width is at most $R>0$ and its conditional
bias is at most $b$ at all parameters, [ScoreTail](../Rati/Learning/ScoreTail.lean)
and `LawFamily.score_confidence` give the same inequality with
$\varepsilon-b$ in place of $\varepsilon$ whenever $\varepsilon\ge b$.
The width matters even when a short record suffices in principle.
For a design where all actions have the same weakening signal,
[fresh panels](SLT_BATCH_MOMENTS.md) use a second-moment estimate.

## What if a person can only send a bit?

Use the same randomized question for everyone, with the probability
of yes proportional to their table score above its lower endpoint.
This matches the consistency threshold even for [noisy links](SLT_LINKS.md)
of different known reliabilities. In contrast a [whole distribution](SLT_ONE_BIT.md)
with infinitely many possible feature values needs a growing list
of distinct binary questions.

## Why linear scoring suffices

[ScalarRecovery](../Rati/Math/ScalarRecovery.lean) considers the
compact convex set of feasible pairs of observation and target.
It gives the following sharp criterion at noise radius $r\ge0$.

$$
 \|A_k(\mu)-A_k(\nu)\|_\infty\le 2r
    \quad\Longrightarrow\quad
 |m(\mu)-m(\nu)|<2\varepsilon.
$$

The criterion is necessary because the midpoint of the two record
laws could be observed under either population. For sufficiency,
enlarge the feasible set by noise in the observation coordinates
and translate a copy upwards by $2\varepsilon$. The sets are disjoint.
A separating hyperplane gives an affine report accurate to strictly
less than $\varepsilon$ throughout the enlarged set. On probability
vectors its offset can be included in every entry of a score table.
In the noiseless exact case, the space of affine reports is finite
dimensional and closed even for pointwise convergence.

This is optimality for **deterministic bounded frequency error**.
The statistical results prove consistency and probability bounds.
They leave open the best possible finite-sample risk for random
frequencies. The existence proofs for general tables and precision
schedules use compactness and need not give efficient algorithms.

Run `lake build RatiSLTExamples.TwoRewards` to check the chain
or `bash tools/check_slt.sh` to include the combined axiom audit.
