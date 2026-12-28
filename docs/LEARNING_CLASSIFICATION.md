# Which questions can independent samples answer?

A fixed sample can be useless for a worst-case guarantee even when one learner gets the right answer with probability tending to one at **every** fixed population. Rati gives exact criteria for both questions. They apply to an arbitrary family of distributions on a finite alphabet.

For the [noisy parity decision](PARITY_SAMPLING.md#deciding-at-every-fixed-population), the best uniform success is $1/2$ at every sample size. Pointwise success tends to one. For the [exact order of a tag](CONDENSATION_LEARNING.md) on a cubic source with unrestricted tag bias, the corresponding values are **zero** and **one half**.

On [one infinite stream](LEARNING_STOPPING.md), a deterministic list of at most $m$ guesses can eventually contain the correct answer forever exactly when a sequence of finite-sample rules can eventually beat $1/(m+1)$. Committing to a final answer with a lifetime error budget has a stricter local criterion.

## The experiment

Let $\theta$ be an unknown parameter, $p_\theta$ its one-draw law on a finite alphabet $E$, and $f(\theta)$ the requested answer. Neither the parameter space nor the answer space needs to be finite. A [rule](../Rati/Learning/SampleRule.lean) gives each answer a nonnegative probability on each observed word. Every finite sum of those probabilities is at most one. Unallocated mass allows abstention.

After $n$ independent draws the probability of giving answer $a$ is

$$
R_n(p,a)=\sum_{w\in E^n} C_n(w,a)\prod_{i=1}^n p(w_i).
$$

This is continuous even on the full vector space $\mathbb R^E$. Correctness at $\theta$ means answering $f(\theta)$, so abstention counts against success. [Uniform control of wrong answers](#what-if-a-rule-can-abstain) is a separate criterion.

## Uniform success

Put $P_a=\{p_\theta:f(\theta)=a\}$. For every integer $m\ge1$, [`uniform_iff`](../Rati/Learning/UniformClassification.lean) identifies two equivalent conditions.

* Some finite sample and rule have a common success guarantee $b>1/(m+1)$ at **all** parameters.
* The answer range is finite, and at every point of $\mathbb R^E$ at most $m$ of the sets $\overline{P_a}$ meet.

Here a limit law counts even if no parameter realizes it. If $k$ answers meet, continuity forces $k b\le 1$ since all $k$ answer probabilities at that law are at least $b$. An infinite range rules out every positive common bound because a finite collection of words can give substantial probability to only finitely many answers. See [`UniformSuccess.card_mul_le`](../Rati/Learning/LabelOverlap.lean).

Conversely, [compactness of the probability cube](../Rati/Learning/UniformNeighborhood.lean) gives one radius $r>0$ and a list of at most $m$ answers at each empirical distribution. The list includes every correct answer whose distribution is within $r$ in maximum coordinate distance. A uniform guess from the list gives, simultaneously for all parameters,

$$
R_n(p_\theta,f(\theta))\ \ge\
\frac{1-2|E|\exp(-nr^2/4)}m
\qquad(n\ge 1).
$$

The [empirical bound](../Rati/Learning/FrequencyTail.lean) includes zero coordinates. In particular, for a nonempty finite answer range the limiting optimal uniform success is the reciprocal of the maximum number of meeting closures. If **all** labels meet at one law, a fair guess from the whole menu is already optimal for every $n$, including zero.

## Pointwise success

A sequence of rules **beats** $1/(m+1)$ if, for each fixed $\theta$, its success is strictly larger for all sufficiently large $n$. Both the starting time and the size of the advantage can depend on the parameter. The advantage may tend to zero.

[`pointwise_iff`, `pointwise_iff_exhaustible` and `pointwise_iff_rate`](../Rati/Learning/PointwiseClassification.lean) show that the following are equivalent.

1. A sequence beats $1/(m+1)$.
2. The answer range is countable. Each $P_a$ can be enlarged to a countable union $F_a$ of closed sets in $\mathbb R^E$ such that **at most $m$** of the $F_a$ contain any **realized** law.
3. The parameters are an increasing union of submodels, each satisfying the uniform criterion above with the same $m$.
4. For any one chosen function $g(n)\to\infty$ with $g(n)/n\to0$, there is a sequence with
   $$
   R_n(p_\theta,f(\theta))\ \ge\ \frac{1-2|E|\exp(-g(n))}{m}
   $$
   eventually at every $\theta$.

The order of quantifiers in the last statement matters. The procedure can depend on $g$. The theorem gives no uniform bound on when the displayed inequality begins to hold.

**Why a vanishing advantage is enough.** For answer $a$, use the union over $j$ of the [closed sets](../Rati/Learning/PointwiseLists.lean) where $R_n(p,a)\ge1/(m+1)$ for all $n\ge j$. At a realized law the correct answer eventually satisfies strict inequality. If $m+1$ answers met the weak inequalities there, the total would eventually exceed one.

**How to handle missing limit laws.** At a finite stage keep only finitely many labels and closed sets. The region covered by at most $m$ labels is open. [Exhaust this region from inside by closed sets](../Rati/Learning/ClosedStages.lean). At a point in several retained pieces, the largest contributing stage already contains all the earlier witnesses and enforces the multiplicity bound. This gives [uniform subproblems](../Rati/Learning/ClassificationExhaustion.lean) controlling *all* their limit laws. At time $n$ use the largest feasible stage up to $n$. [Every fixed stage eventually qualifies](../Rati/Learning/PointwiseRate.lean) since its error bound is exponential.

## Where can the error decay exponentially?

Set $m=1$. [`learnable_iff`](../Rati/Learning/ConsistentLearning.lean) says that consistent learning is equivalent to countable answer range and each answer being a **relative $F_\sigma$ set** of observed laws. Equivalently, for every $a$ there are closed sets $F_{a,j}$ such that

$$
 f(\theta)=a\ \Longleftrightarrow\ p_\theta\in\bigcup_j F_{a,j}.
$$

In particular, for a countable parameter space the only obstruction is asking for different answers at identical laws.

Assume a consistent procedure exists. The following boundary holds at each parameter.

* If the answer is locally constant **among realized laws with the same support**, exponential accuracy is possible there.
* Otherwise, for every consistent procedure and every $0<b<1$, the error at that parameter is eventually **strictly larger** than $b^n$.

[One deterministic procedure](../Rati/Learning/LocalAccuracy.lean) based only on empirical frequencies attains exponential accuracy simultaneously wherever possible and the chosen subexponential rate everywhere. For this total decision the answer type is assumed nonempty. [Empirical support](../Rati/Learning/EmpiricalSupport.lean) eventually matches true support with exponentially small error. The [adaptive decision](../Rati/Learning/AdaptiveDecision.lean) respects all sufficiently large neighborhoods where the label is constant on that support.

For the converse take $b<t<1$. A sufficiently close same-support rival $q$ with another answer satisfies $p(e)\ge t q(e)$ for all letters. Consequently $R_n(p,a)\ge t^n R_n(q,a)$ for the rival's answer $a$. Consistency at $q$ eventually forces an error of at least $t^n/2>b^n$ at $p$. [`Consistent.slow`](../Rati/Learning/LocalSeparation.lean) covers randomized rules too.

This classifies the **existence** of a positive exponential rate. The best possible exponent is a further question.

## What if a rule can abstain?

Suppose the probability of a wrong definite answer is at most $\delta\in[0,1]$ at every parameter. If $m>1$ labels meet at a law, the probability $B$ of giving any definite answer there satisfies

$$
(m-1)B\le m\delta.
$$

For each of the $m$ labels the total probability of giving a different answer is at most $\delta$ by continuity. Summing over the labels proves the inequality. With infinitely many meeting labels every finite list of answers omits a possible truth, so $B\le\delta$.

[`definite`](../Rati/Learning/ReliableClassification.lean) takes a supremum over finite answer lists and finite deadlines. For a rule that can stop, use the answers already given by deadline $n$ as $C_n$. The bound holds for their supremum if every deadline respects the same error budget. Lean does not require the family to be generated by a stopping rule. For a [simultaneous guarantee](LEARNING_STOPPING.md#a-confidence-sequence), the learner spends one error budget over all prefixes. This also controls adaptive choices of when to stop.

On a [dense menu](../Rati/Learning/DenseLabels.lean) all labels meet at every law. The exact attainable interval for $B$ is $[0,\min(1,m\delta/(m-1))]$ for $m$ labels and $[0,\delta]$ for an infinite menu. [`DenseLabels.coverage` and `infinite_coverage`](../Rati/Learning/AbstainingGuess.lean) give matching rules by thinning a uniform guess or occasionally naming one fixed answer.

## Moving between models

A [continuous population statistic](../Rati/Learning/ContinuousStatistic.lean) lets us work in a simpler parameter space. We require a continuous readout from the one-draw law, together with a continuous family through *each* realized law that takes every parameter value with the same support. The readout transfers constructions, and each family transfers obstructions. [Uniform overlap, countable closed lists and local separation](../Rati/Learning/ContinuousStatistic.lean) can all be tested on the statistic. This is a statement about these classification criteria. It does not imply finite-sample Blackwell equivalence.

The [threshold](../Rati/Learning/ThresholdClassification.lean) and [dense menu](../Rati/Learning/HalfBoundary.lean) results give two different applications. See also [decision comparison](LEARNING_COMPARISON.md) for quantitative simulation of finite experiments.

All the existence arguments allow classical choice. They neither assume an effective enumeration of the possible laws nor produce an algorithm for deciding arbitrary real equalities.
