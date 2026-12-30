# When does forming a concept pay?

[Research tree](LOGICAL_INDUCTION_TREE.md) · [Bit-cost model](LOGICAL_COMPLEXITY.md) · [Singular learning and search](LOGICAL_SLT.md) · [Learned example](../RatiSLTExamples/InductionCopies.lean)

Suppose several phenomena arrive interleaved. Which observations should share a predictor? In the [fair disclosure market](LOGICAL_COMPLEXITY.md), the answer depends on what each predictor can see and how many parameters it has to learn. There are three distinct results.

| Question | Answer |
| --- | --- |
| Does safety on every part imply safety on the whole? | With a shared history, yes for finitely many labels. With isolated histories even two recurrent labels can fail. |
| When does it help to learn a separate bias for each label? | Compare the increase in fitted log likelihood with the extra sum of half-log sample sizes. There is a pathwise error bound. |
| Can the market learn which partition to use? | One polynomial-time forecaster can compete with a countable library given a common polynomial evaluator. Such a library always misses some efficiently exploitable paths. |

The results are individual-sequence statements. There is no assumption that the data came from a Bernoulli process or that observations within a concept are independent.

## Shared and isolated observations

A router $s(w)$ assigns the **next** observation a natural number after reading the public prefix $w$. Replaying $s$ at earlier prefixes gives a record $w_i$ of the bits assigned label $i$. The cost of replay is charged. The current bit is unavailable when selecting its label.

A test on label $i$ can only bet when $s(w)=i$. A **shared** test reads $w$. An **isolated** test reads only $w_i$, so even the global date and gaps between observations are unavailable. [Selection](../Rati/LogicalInduction/ForecastRecord.lean) proves that an infinite selected sequence from a safe path is itself safe for any fast causal router.

For a common forecast, the product of the capitals from label-restricted copies is exactly its global capital. If the path uses finitely many labels, unbounded capital implies an unbounded factor. Conversely a fast router lets a global observer implement any shared test. This proves [`finite_iff`](../Rati/LogicalInduction/ForecastRouting.lean) for any adaptive router using finitely many labels on the path.

For an efficient schedule depending only on the date, [`schedule_iff`](../Rati/LogicalInduction/ForecastLocalization.lean) proves a converse. Testing each part with shared observations suffices **on every path if and only if the range is finite**. Start from a safe path and force true on the first visit to each label. A global rule doubles once per new label. A specialist can gain at most one extra doubling over a rule that [replays the edits](../Rati/LogicalInduction/ForecastNewLabels.lean) on the original path. This works even for a schedule where every label recurs arbitrarily late.

## A concept can carry a prediction

Take a safe sequence $y$ and repeat each bit twice. Both parity records are precisely $y$. Every pair of efficient isolated experts fails to win. A shared observer copies the previous bit on the second date of each pair and otherwise abstains. Its capital after $2n$ bits is $2^n$.

Now replace the second label by two labels, according to the value of the first bit of the pair. Each new record consists of just one symbol whenever it is nonempty. The label conveys information. More generally [`choice_eq`](../Rati/LogicalInduction/ForecastPanel.lean) realizes **any** efficient deterministic next-bit rule using two constant experts and an efficient router. Measuring the experts alone would omit the computational work of the router.

The [learned version](../RatiSLTExamples/InductionCopies.lean) starts every expert at probability one half. It includes both the original parity split and the refinement in the library. On **every** duplicated sequence its log wealth after $2n$ observations is at least

$$
n\log 2 - 3\left(\tfrac12\log(2n+1)+1\right)-4\log 2.
$$

The first term is the gain of the copy rule. Three separate biases have to be estimated. The final four bits pay for competing with the refinement at index one. On duplicated safe data this learned strategy exploits a path that defeats every pair of isolated parity experts. No learner here is given the correct conditional probabilities. The proposal for the refinement is supplied.

## How much faster can separate learning be?

Use the [Krichevsky–Trofimov predictor](../Rati/LogicalInduction/ForecastBernoulli.lean) independently in each record. With $a$ ones and $b$ zeros its next probability of one is $(a+1/2)/(a+b+1)$. This is a polynomial-time exact rational calculation. Write $n_i=|w_i|$, let $C$ contain the labels used so far, and put $N=|w|$. All logs below are natural. Define

$$
F_s=\sum_{i\in C} n_i D_{\rm KL}(\widehat p_i\Vert 1/2),\qquad
L_s=\tfrac12\sum_{i\in C}\log(n_i+1).
$$

Here $\widehat p_i$ is the observed fraction of ones. Each term of $F_s$ is the [best log likelihood gain over a coin](../RatiSLT/InductionFit.lean) from one retrospectively fitted Bernoulli parameter. A symbol with count zero contributes zero even at a boundary optimum. The family paying out according to its half-count predictions has capital $D_s$. The [uniform guarantee](../RatiSLT/InductionPartition.lean) is

$$
\left|\log D_s-(F_s-L_s)\right|\le |C|.
$$

It covers adaptive labels, boundary records, every horizon and even a growing library of labels. The proof first factors the capital by record. For a single record the probability of its ordered observations is $H(a)H(b)/(a+b)!$, where $H(k)=(2k)!/(4^k k!)$. [Stirling bounds](../RatiSLT/InductionStirling.lean) leave at most one nat of error. Thus the regular half-log learning coefficient appears **pathwise**. The [singular volume law](LOGICAL_SLT.md) addresses a different experiment and allows other coefficients and logarithmic multiplicities.

[`minimax`](../RatiSLT/InductionPartition.lean) gives a matching lower bound. For every causal alternative $f$ there is one infinite sequence where, at every prefix, $f$ either assigns the prefix zero probability or incurs regret at least $L_s-|C|$ against the fitted table. Release true exactly when $f$ forecasts below the half-count predictor. This [self-referential choice](../Rati/LogicalInduction/ForecastContrarian.lean) ensures that $f$ never assigns more probability to the chosen bit. With adaptive labels the occupancy counts in this lower bound are those on the witness path.

### Splitting versus pooling

Let $F_0,L_0$ denote the one-record values. [Both differences](../RatiSLT/InductionGain.lean) $F_s-F_0$ and $L_s-L_0$ are nonnegative. The first is $N$ times empirical mutual information between label and outcome. The second charges for estimating separate biases. The split wins in log wealth whenever

$$
F_s-F_0 > L_s-L_0+|C|+1.
$$

Reversing the inequality with a margin of $|C|+1$ in the other direction certifies that pooling wins. Inside this interval the exact factorial formula is available. A split can be statistically beneficial while taking more processor time.

[`test_exact`](../RatiSLT/InductionPartitionTest.lean) gives a second decision rule. With boundedly many labels along a path, this particular trader exploits **exactly when** $F_s-L_s$ is unbounded above. With growing label counts the error term matters. Assigning each date a new label makes the predictor quote one half forever. On a safe path every efficient router satisfies $F_s\le L_s+|C|+O(1)$, with the constant allowed to depend on the router and path.

## Paying for the choice of partition

[`learn_partitions`](../Rati/LogicalInduction/ForecastLibrary.lean) allows countably many candidates, each made of an adaptive router and arbitrary proper isolated experts. A single evaluator for each component must run in polynomial time in its inputs, including the binary indices. For each index $i$ and every word, simultaneously,

$$
D_i(w)\le 2^{3i+1}D_{\rm learner}(w).
$$

[`adaptive`](../RatiSLT/InductionPartition.lean) combines the two charges. Competing with a table fitted in partition $i$ costs at most $L_i+|C_i|+(3i+1)\log 2$ nats, with [an explicit guarantee against any fixed table](../RatiSLT/InductionComparator.lean). The last charge grows with the **index value**, so the order in which we propose concepts matters. No optimality claim is made for this charge.

The [learner](../Rati/LogicalInduction/ForecastLearner.lean) admits candidates $0$ through $k$ on day $k$ with their full retrospective capital weighted by $8^{-k}$. A reserve $2/2^k$ funds the remaining admissions. Predict in proportion to the two possible next values of the portfolio plus reserve. This uses only a finite triangle of evaluations, retains a positive forecast for each outcome, and reinvests slack.

This also yields [one trader](../Rati/LogicalInduction/ForecastLibrary.lean) which exploits every path exploitable by **any** desk in a jointly fast family. The index $k$ also guesses a funding level $k+1$. The bound covers the desk's live marks on outstanding claims. It applies to all binary tape machines on any fixed polynomial clock with a common fast decoder. The learner may take more time than that clock. The [diagonal separation](LOGICAL_COMPLEXITY.md#why-a-single-fast-evaluator-misses-opportunities) proves why allowing a different clock per program changes the result.

## Open problems

* Can a scheduler achieve a much smaller charge for the index without evaluating exponentially many candidates? A lower bound must specify the representation and the cost of evaluating unseen candidates.
* Which submarkets can share a compressed record without losing exploitable signals? A restriction on the router is necessary if local model simplicity is intended to mean computational simplicity.
* Can the market grow new partitions by paying for their construction and retain a guarantee against all affordable proposal procedures? The library theorem assumes a common evaluator. It leaves the proposal mechanism open.

The [logical audit](../examples/LogicalLearningAudit.lean) covers the rational construction. The [SLT audit](../RatiSLTExamples/InductionAudit.lean) covers the real-valued bounds and learned example.
