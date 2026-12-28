# When can a learner safely stop?

A learner who can revise an answer forever may eventually be right on almost every stream, yet have almost no chance of being able to commit.

At the [private-mask transition](PARITY_SAMPLING.md), one learner can eventually recognize the tie as “no gain” almost surely. Give a different procedure a 5% budget for ever giving a wrong answer, uniformly over populations. At the tie it can answer at all on **at most 10%** of streams. Away from the tie, one such procedure stops almost surely with an exponentially decreasing waiting-time tail.

The [tag-order example](CONDENSATION_LEARNING.md) gives a larger separation. Two revisable guesses eventually include the true order almost surely. With an infinite dense menu, even reaching **some nonempty finite list**, of any size, has probability at most 5% under the same confidence requirement.

## One experiment, four criteria

Write $p_\theta$ for the distribution of one observation on a finite alphabet $E$ and $f(\theta)$ for the requested answer. Parameters and answers can be arbitrary types. A law is **realized** when it equals some $p_\theta$. A limit law belongs to the closure of the set of realized laws. Distances below are maximum coordinate differences.

For $m\ge 1$, say a law admits a [local menu](../Rati/Learning/LocalMenu.lean) of size $m$ if **one** open neighborhood of the law needs at most $m$ distinct answers. For the positive-error rows take $0<\delta<1/(m+1)$.

| Goal for one procedure | Exact condition |
| --- | --- |
| A revisable list of size at most $m$ eventually includes the truth forever, almost surely at every population | The [pointwise closed-list criterion](LEARNING_CLASSIFICATION.md#pointwise-success) |
| A confidence sequence eventually gives a list of size at most $m$ almost surely at every population | Every realized law admits such a local menu |
| The same confidence sequence must also reach a short list almost surely at every missing limit law | Every limit law admits such a local menu, equivalently the [uniform criterion](LEARNING_CLASSIFICATION.md#uniform-success) |
| Zero probability of ever excluding the truth and a positive chance of giving a short list at a specified population | At most $m$ distinct answers among laws whose supports contain that population's support |

The third row asks a question about the size of the report at missing laws. There is no true answer to enforce there. The final row also gives one procedure that succeeds almost surely everywhere the condition holds.

For $m=1$, the second row says the label must be locally constant on the realized laws. The third requires the closures of distinct labels to be disjoint and the range finite. Deleting a threshold law can therefore allow safe stopping throughout the model without a uniform finite deadline.

## Revisable predictions

For every fixed population, the [stream law](../Rati/Learning/SampleStream.lean) is the infinite product of its one-letter distribution. The law of the first $n$ letters is exactly Rati's finite `ProbDist.iid n`. The prefixes are dependent.

[`pointwise_iff_recovers`](../Rati/Learning/StreamRecovery.lean) identifies almost-sure list recovery with eventually beating $1/(m+1)$ at every fixed population using randomized guesses. The output list is deterministic and can change forever. Only membership of the true answer has to stabilize. In the reverse direction, successful membership at every sufficiently late time almost surely forces membership probability to tend to one. A uniform guess from the list then beats the next reciprocal.

The construction gives a stronger conclusion. Fix any $g(n)\to\infty$ with $g(n)/n\to0$. One list procedure works for every population and every integer $k\ge0$, with

$$
\sum_{n=0}^\infty n^k e^{g(n)}
  \Pr_\theta\{f(\theta)\notin L_n\}<\infty.
$$

Use the earlier [exhaustion by uniform problems](../Rati/Learning/ListRecovery.lean) with the exponent strengthened to $g(n)+\sqrt n$. The remaining [weighted series](../Rati/Learning/StretchedExponential.lean) is summable. The first Borel–Cantelli lemma handles arbitrary dependence between times. Neither the value of the sum nor the starting time is uniform over populations.

For a single answer on a nonempty answer type, [`Learnable.stabilizes`](../Rati/Learning/StreamLearning.lean) gives the same guarantees and exponential accuracy wherever possible. [`Reports.last_error`](../Rati/Learning/PredictionTail.lean) shows that an exponential bound on one-time error is equivalent to an exponential bound on the probability of **any** error from time $n$ onward. The exponential base may change. For a consistent learner the [obstruction](../Rati/Learning/LocalSeparation.lean) comes from other answers arbitrarily close on the **same support**. A learner allowed to revise can use the first appearance of a new letter to correct itself.

## A confidence sequence

At time $n$ return a set $C_n$ determined by the first $n$ observations. Require for every $\theta$

$$
\Pr_\theta\{\exists n,\ f(\theta)\notin C_n\}\le\delta.
$$

The initial set may contain every label. [`Short m`](../Rati/Learning/ConfidenceSequence.lean) requires a nonempty set with at most $m$ elements. No monotonicity is required. Replacing a singleton with a different answer later cannot undo an earlier error.

Let $B_m(p)$ be the probability of ever reaching such a set on a stream of law $p$. If every neighborhood of $p$ contains at least $k>m$ possible answers, then

$$
(k-m)\, B_m(p)\ \le\ k\delta .
$$

**Why changing rivals still count.** At a fixed deadline $n$ the set of words is finite. [One continuity estimate](../Rati/Learning/SampleContinuity.lean) controls the probabilities of every event on those words within $\varepsilon$ for nearby laws. Choose $k$ different labels occurring that close to $p$. At $p$ each label has probability at most $\delta+\varepsilon$ of having been excluded by $n$. If a short report has appeared by then, at least $k-m$ of the labels have been excluded. Sum the indicators, let $\varepsilon$ tend to zero, then let the deadline tend to infinity. [`Confidence.resolution_le`](../Rati/Learning/ConfidenceLimits.lean) proves the bound even when none of the rival labels recurs along the approach to $p$.

If there are infinitely many answers in every neighborhood, let $k$ grow. Then $B_m(p)\le\delta$ for every $m$. The events increase with $m$, so the same bound holds for ever reaching **any** finite nonempty report. This includes list sizes chosen after seeing the data.

## A construction for all list sizes

Check at $N_j=2^j$ observations and hold the most recent set between checks. Charge

$$
\delta_j=\frac{\delta}{(j+1)(j+2)},\qquad
r_j=2\sqrt{\frac{\log(2|E|/\delta_j)}{2^j}}.
$$

The charges telescope to $\delta$. With probability at least $1-\delta$, the empirical law $q_j$ at **each** check is within $r_j$ of the true law. See the [budget](../Rati/Learning/DyadicBudget.lean) and [simultaneous guarantee](../Rati/Learning/DyadicStream.lean).

Keep the label of every law within $r_j$ of the best possible fit. [`nearBest`](../Rati/Learning/ConfidenceRegion.lean) uses the equivalent comparison with all competitors, so it works even when the infimum is unattained. On the simultaneous event the true answer is always retained. At any limit law with a local menu of size $m$, one fixed menu eventually contains every reported answer on all sufficiently accurate samples. The required accuracy here is a fixed fraction of the neighborhood radius. Its failure probability falls exponentially in sample size. Thus one [confidence sequence](../Rati/Learning/DyadicConfidence.lean) resolves all achievable sizes at once.

[`resolution_iff`](../Rati/Learning/Resolution.lean) closes the gap. A probability strictly above $(m+1)\delta$ of ever reaching $m$ labels is possible exactly where that construction succeeds with probability one. Requiring success at every limit law also forces finitely many answers by compactness. [`resolution_limits_iff`](../Rati/Learning/UniformResolution.lean) recovers the fixed-sample uniform criterion.

## Giving one final answer

A [decision](../Rati/Learning/SequentialDecision.lean) can wait or answer at each prefix. `Safe` charges the event that **any** answer is wrong. The [first definite answer](../Rati/Learning/SafeStopping.lean) inherits the bound. Its time is a [Mathlib stopping time](../Rati/Learning/FirstPassage.lean) for the filtration of observed prefixes, with $\top$ for silence forever. The guarantee covers data-dependent choices of when to look. It does not bound the conditional error given that the procedure spoke.

For positive $\delta<1/2$, [`safe_stopping_iff`](../Rati/Learning/SafeStopping.lean) requires local constancy across **all** supports. To see the difference from revisable predictions, consider whether a Bernoulli probability is positive. Predict “no” until a one appears. Errors decay exponentially at every fixed probability and vanish identically at zero. Yet the all-zero stream at zero can never justify a safe final “no” against arbitrarily small positive probabilities.

At zero error, [`confidence_zero_iff`](../Rati/Learning/PossibleAnswers.lean) identifies the smallest possible report on each word. It contains precisely the labels under which that word has positive probability. [`possible_exponential`](../Rati/Learning/SupportAnswers.lean) shows how quickly the set becomes the labels of laws that contain the whole true support. [`zero_stopping_iff` and `Safe.exact_earliest`](../Rati/Learning/ZeroErrorStopping.lean) prove feasibility and the earliest-answer property. At any possible history where another zero-error rule answers, the first-singleton procedure already has that same answer available.

For a [continuous statistic with support-preserving families](../Rati/Learning/StatisticStopping.lean), every statistic value is possible on every realized support. Any nonconstant question about it precludes zero-error stopping anywhere. For positive budgets the ordinary and same-support local tests coincide.

## Related work and scope

For binary testing, Boeken, Skapinakis, Genin and Mooij relate consistency to relative $F_\sigma$ sets, two-sided uniform wrong-answer control to relatively clopen hypotheses, and uniform testing under additional conditions to separation of closures. Their setting permits more general observation spaces and specifies precision requirements. See [Theorems 3–6](https://arxiv.org/pdf/2601.13946#page=8). The correspondences here concern the criteria on a finite alphabet. The time-uniform claim in this guide is a separate Lean proof on one product stream.

Howard, Ramdas, McAuliffe and Sekhon develop [confidence sequences using geometric epochs](https://arxiv.org/pdf/1810.08240#page=8). Rati uses only fixed-size concentration at powers of two and keeps the last result between them. It makes no optimal-constant claim.

The general learners and confidence sets allow classical choice. They provide no decision procedure for membership in an arbitrary family of laws. [The rational parity monitor](PARITY_SAMPLING.md#checking-an-unbounded-stream) is executable and stops almost surely off the exact transition. At equality it [eventually displays silence](../Rati/Condensation/ParityWatch.lean) almost surely. The chance of another answer after a given check is controlled by the [remaining budget](../Rati/Learning/RemainingBudget.lean).
