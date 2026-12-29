# One bit per person, kept over time

Ask **“Were both actions positive?”** One new person answers at each date. Keep their answer and its date. With two actions per person, an unknown distribution of traits on $[-1,1]$, and mismatch $d_i=1/\log(i+2)$, this archive learns the **whole distribution**. Every person gets the same question forever.

With mismatch $(i+1)^{-\alpha}$, $\alpha>0$, and noiseless transmission, that same question learns moment $k\ge1$ exactly when $\alpha k\le 1/2$. The equality case matters. Even an adaptive researcher keeping every original action cannot cross it.

## Hold the experiment fixed

[RetainedGate](../RatiSLTExamples/RetainedGate.lean) also checks a direct comparison at $d_i=1/(i+1)$ with $(i+1)^i$ people per date. Each person's two signs are independent given their trait $x$, with mean $\tanh(d_i x)$. The people are independent samples from the same population.

| What is available at stage $n$? | What can we learn over all populations? |
| --- | --- |
| This panel's gate answers | Exactly the continuous functions of the mean |
| This panel's full records | Exactly the continuous functions of the first two moments |
| Gate answers from every panel so far | Every continuous decision, including the law itself in the weak topology |

Even the raw records from the current panel leave [limiting squared error $1/64$](SLT_FOLLOWUP.md#three-error-calculations) for mean absolute deviation. The gate archive is sufficient for consistency. The cost is one bit **per person**. The archive grows. Computing the estimate can also use working memory.

The [fresh-panel gate](SLT_GATE.md) separates the members of any given countable list in this example. With retention we can dispense with the list. A single alternative population now has to fit every earlier mismatch.

## Which fixed questions work?

A randomized table $Q$ gives a probability of saying yes at each of the four words. Its yes probability is

$$
 C + A\int\tanh(d_i x)\,d\mu(x)+ B\int\tanh(d_i x)^2\,d\mu(x),
$$

where $A=(q_{++}-q_{--})/2$ and $B=(q_{++}+q_{--}-q_{+-}-q_{-+})/4$. Write $S_i$ for the total [link strength](SLT_LINKS.md) at this date. Only orders $k\ge1$ with

$$
 \sum_i S_i d_i^{2k}=\infty
$$

can be learned. Among those orders the [classification](../RatiSLT/TwoReportOrders.lean) is exact.

| Coefficients | Example | Orders learned |
| --- | --- | --- |
| $A\ne0$, $B\ne0$ | Both positive | All qualifying orders |
| $A\ne0$, $B=0$ | First positive | Odd orders |
| $A=0$, $B\ne0$ | Both signs agree | Even orders |
| $A=B=0$ | Ignore the record and toss a fair coin | None |

The four deterministic tables with both coefficients nonzero are the indicators of $++$ and $--$ and their complements. The gate itself has $A=1/2$, $B=1/4$.

For two fixed populations first differing at order $k$, a mixed table has a gap asymptotic to a nonzero constant times $d_i^k$. Odd and even powers occur in different terms so the leading difference cannot cancel. With just one term present, use the first difference of the corresponding parity. For the converse, a table with $B=0$ can be [simulated](../RatiSLT/TwoReportArchive.lean) by copying a single action into both positions. A table with $A=0$ gives exactly the same answer law after averaging a population with its reflection.

## Arbitrary panel sizes, record lengths and links

At date $i$ observe $N_i$ new people with $m_i$ actions per person. Both counts may vary, even reaching zero. The known mismatches $d_i$ tend to zero and are eventually positive. One bit from each person passes through a known binary-input channel with finite output. Different people can have different channels. A local protocol can choose each question using **every** earlier received reply, even across panels. Nobody sees anyone else's raw record. The decoder can use the full received transcript.

Set $b_i=\min(1,m_i d_i^2)$, and let $w_k=1$ for odd $k$, $2$ for even $k$. Keep precisely the positive orders with

$$
 \sum_{i:m_i\ge w_k} S_i b_i^k=\infty.
$$

* **One schedule for all targets.** There is a deterministic question for each panel. Everyone in the panel gets that question. These choices can be made before seeing any replies or choosing a target, using the schedule and links. The [construction](../RatiSLT/RetainedBits.lean) works simultaneously for every qualifying order.
* **Every continuous decision.** For a continuous metric-valued $F$, pointwise consistency with full local feedback is possible exactly when equality on these moments implies equality of $F$. In that case the deterministic questions achieve uniform consistency. The estimate can depend on $F$.
* **Actions with ties.** For continuous nonnegative loss on a finite menu, the [criterion](SLT_TABLE_DECISIONS.md) is one common zero-loss action on each group with matching accessible moments. Even for a fixed prior and bounded measurable loss, the same questions match full feedback.
* **Every fixed prior.** For a bounded measurable real target, posterior mean squared error vanishes exactly when the moments determine the answer on one common set of prior probability one. If this fails, a [single positive error floor](../RatiSLT/RetainedPrior.lean) holds across all horizons and all local feedback policies for this prior and target. Checking almost every pair from the prior can [miss the obstruction](SLT_POOLED_PRIOR.md).
* **Noiseless links.** Then $S_i=N_i$. The criterion is exactly the one for [keeping the raw actions](SLT_RETAINED_PANELS.md), for both continuous decisions and prior-specific consistency.

Theorems concern error tending to zero. They give no guarantee of equal accuracy, rates, computation or decision values at finite horizons. The researcher may know the entire design in advance. The cost of specifying the questions and the feedback channel are outside the accounting.

## Three thresholds on the same links

At stage $n$ take $n$ actions per person at $d_n=n^{-\alpha}$ and $\lceil n^\beta\rceil$ people, with $\alpha,\beta>0$. Suppose total link strength equals the number of people times $n^{-\lambda}$ eventually. For order $k$ put $a=k\max(0,2\alpha-1)$.

| Experiment | Exact requirement |
| --- | --- |
| Individual bits, current panel | $\lambda+a<\beta$ |
| Joint sender sees the current panel | $\max(\lambda,a)<\beta$ |
| Individual bits, all panels retained | $\lambda+a\le\beta+1$ |

Retention changes the contribution of one stage into a series. The order-$k$ contribution is comparable to $n^{\beta-\lambda-a}$. At the new boundary the evidence grows harmonically. [RetainedPowers](../RatiSLTExamples/RetainedPowers.lean) proves all three rows and allows $\beta=0$ in the retained row.

Two other checked examples show why the distinctions matter.

* In the [pooling example](SLT_BATCH_BITS.md), with unmarked flips, $S_n=n$ and $b_n=1/n$. Current individual reports learn only constants. Retaining them gives precisely functions of the first two moments because $\sum_n n^{1-k}$ diverges through $k=2$. Joint access to just the current panel recovers the whole law.
* Take one new person per date with $n$ actions and $d_n=n^{-1/4}$. A marked erasure channel keeps a bit with probability $1/n$. An unmarked flip channel has crossover $(1-1/n)/2$. Both guess a fair bit with probability $(1+1/n)/2$. With retention, marked answers recover the entire law. Unmarked answers permit only constants over the full model, even with feedback. The strengths are $1/n$ and $1/n^2$. Dropping the cap on $b_n$ would incorrectly predict that the unmarked channel permits the second moment.

## Why a common question can suffice

1. **Choose the dates.** For each order and accuracy assign dates preserving divergence of the relevant sum. Countably many assignments can use disjoint sets of dates. The [Baire argument](../Rati/Math/DivergentSchedule.lean) uses the fact that after any finite prefix we can still give one job enough dates to exceed any fixed threshold.
2. **Choose the bit.** When $m_i\ge k$, use a parity of block majorities at the assigned precision. With shorter records take one sign for an odd order, or agreement of two signs for an even order. [RetainedVotes](../RatiSLT/RetainedVotes.lean) lower-bounds the squared gap of the signed means for each fixed pair differing sufficiently at order $k$. Every distinct pair reaches some assigned precision.
3. **Combine the replies.** Sum each panel's individual channel scores and divide by $\sqrt{S_i}$, using zero when $S_i=0$. This has [variance at most two](../Rati/Learning/BinaryAccumulation.lean) and mean $\sqrt{S_i}$ times the expected signed bit. The [affine estimation theorem](../Rati/Learning/AffineEstimation.lean) combines a divergent sum of squared mean differences, compactness and convexity into a uniform estimator of each moment.
4. **Bound all other surveys.** For a record pair with Bhattacharyya coefficient $r$, sending a local bit through strength $s$ gives [output deficit](../Rati/Learning/BinaryHellinger.lean) at most $4s(1-r)$. The bound uses the midpoint of the two record laws. If all qualifying moments agree, the panel deficits have [finite weighted sum](../RatiSLT/RetainedLimit.lean). A [transcript bound](../Rati/Learning/BinaryHistory.lean) leaves positive common probability mass across every horizon and policy. Neither the test nor the number of earlier replies enters the bound.
5. **Transfer to the decision.** [MomentArchive](../RatiSLT/MomentArchive.lean) uses two facts shared by the raw archive, the scheduled bits and the fixed two-action tables. We can estimate every listed moment. Populations agreeing on the list keep some common mass forever. These give the criteria for fixed pairs, countable lists, continuous targets and individual priors.

## Where this sits

[Fox, Kim, Ryan and Bajari](https://www.nber.org/papers/w14934) study identification of the mixing distribution in random-coefficients logit models. Here the additional question is how much evidence survives a specified sequence of diminishing inputs and noisy one-bit channels. [Juditsky and Nemirovski](https://arxiv.org/abs/0908.3108) give computational approaches to estimation of linear functionals on convex models. That is a useful direction for turning the existence proof for affine weights into a finite design algorithm. Comparisons of [Blackwell dominance in large samples](https://doi.org/10.3982/ECTA17548) ask for a stronger comparison than having the same collection of consistently estimable decisions.

```sh
lake build RatiSLT.RetainedPrior RatiSLT.TwoReportOrders \
  RatiSLTExamples.RetainedGate RatiSLTExamples.RetainedPowers
```
