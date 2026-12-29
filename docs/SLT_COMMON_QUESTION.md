# Which decisions need only one common question?

A researcher wants a scalar measure of how different the people in a population are. Can everyone answer just one common yes-or-no question about their own history?

Consider variance on $[-1,1]$. A population split evenly between $-1$ and $1$ has variance one. For every continuous individual score $g$ there is a point $x$ with

$$
 g(x) = \frac{g(-1)+g(1)}2.
$$

A population concentrated at that point has variance zero and **the very same average score**. Every single continuous score has this problem. What if the researcher changes the question every time, so the troublesome point keeps moving?

[BatchVariance](../RatiSLT/BatchVariance.lean) proves that even pointwise consistency is impossible with one common question. Once the second moment is affordable, two deterministic questions suffice. Give each person just one question, using one group for the mean and the other for the second moment.

For a larger menu there is an [exact dimension formula](SLT_DIMENSION.md). A single numerical answer can require ten different questions even when everyone sends just one bit. [Mean absolute deviation](SLT_FOLLOWUP.md) requires an unbounded list under preassignment. One follow-up suffices if the second group can use a question chosen from the first group's answers. Both variance and mean absolute deviation have minimax squared error exactly $1/4$ at every panel size with one common question.

## The criterion

Let $\mu$ be an arbitrary probability measure on a compact metric space of types $W$. At a given stage each participant has a new, independent type drawn from $\mu$ and a finite record generated conditional on that type. Every participant applies the **same** possibly randomized yes-or-no table to their record. Coins are independent. Each answer goes through its own known finite-output [link](SLT_LINKS.md). The question can change between stages. The estimator sees only the current answers.

For a nonconstant continuous target $F$ with values in a metric space, one common question imposes an extra condition beyond the experiment's ordinary budget.

> There must be a continuous $g:W\to\mathbb R$ such that equal population means of $g$ imply equal values of $F$.

Equivalently $F$ is a continuous function of one mean on the attainable interval. The outer function need not be one-to-one. For example, $M_1^2$ works. Variance can fail despite being scalar valued.

Two models have matching lower and upper bounds. The lower bound allows pointwise consistency. A design achieving uniform consistency exists whenever the conditions hold.

| Experiment | Ordinary budget, in addition to the one-mean condition |
| --- | --- |
| [Histories with consistent prefixes](../RatiSLT/CommonDecisions.lean) and probabilities continuous in type | $S\to\infty$, and the laws of all eventually available prefixes determine $F$ |
| [Fresh panels](../RatiSLT/BatchCommon.lean) with sign mean $\tanh(dx)$ and positive $d\to0$ | $F$ is determined by the positive moment orders $k$ with $m\ge k$ eventually and $S\min(1,md^2)^k\to\infty$ |

Here $m$ counts actions on one person and $S$ sums the strengths of all links in the stage. A prefix of length $k$ is eventually available if every sufficiently late record is at least that long. Neither schedule needs to be monotone. Constants need no observations.

The two models have different ordinary budgets. In particular the [central sender](SLT_BATCH_BITS.md) who sees an entire fresh panel before transmission has a different criterion. These results also depend on allowing **every** population. On a specified [countable list](SLT_GATE.md), a bit whose leading term contains only $M_1$ can reveal the entire population.

## The target fixes the question's limiting meaning

Choose two populations $p,q$ for which $F(p)\ne F(q)$. Normalize the mean $v(\mu)=\int g\,d\mu$ to have $v(p)=1$ and $v(q)=0$. The normalized $g$ is unique. Here is how to recognize equality of its means directly from the target.

$$
 v(\mu)=v(\nu) \quad\Longleftrightarrow\quad
 F((1-t)\rho+t\mu)=F((1-t)\rho+t\nu)
 \quad\text{for every population }\rho\text{ and }0\le t\le1 .
$$

Comparing just $F(\mu)$ with $F(\nu)$ can miss the difference. For $F=M_1^2$, signals $-1$ and $1$ have equal squared means. Mix either with equal mass at $1$. The squared means become zero and one. The test under every background recovers the distinction that matters for aggregation.

The theorem also constrains the sequence of questions itself. Write $u_i(\mu)$ for the chance that a participant says yes **before transmission** at stage $i$. For every successful sequence the denominator below is eventually nonzero, and at each fixed population

$$
 \frac{u_i(\mu)-u_i(q)}{u_i(p)-u_i(q)}
       \longrightarrow v(\mu).
$$

This conclusion concerns normalized probabilities. It allows the unscaled signal to vanish. For $F=M_1+M_2$ the limiting ratio forces a [sharp precision requirement](SLT_GATE.md#precision-of-a-uniform-draw) on private coins.

## Why the argument works

1. **A small contrast can be cancelled.** Each $u_i$ is affine in the population. If the contrast between $x$ and $y$ is negligible relative to that between $z$ and $y$, dilute $x$ and $y$ towards $z$. A small change in the dilution makes the observed probabilities exactly equal. A [Baire category argument](../Rati/Learning/ScalarObservation.lean) over an open interval of dilutions shows that pointwise consistency already forces $F(x)=F(y)$. Merely finding two moving alternatives would be insufficient.
2. **Normalize at a pair we must separate.** The preceding argument makes every fixed population's normalized sequence bounded. A [simultaneous limit along an ultrafilter](../Rati/Learning/ScalarDirection.lean) gives an affine observable $v$. Its level sets determine $F$. This proof does not require a countable population class.
3. **Use the same background in both comparisons.** If two interchangeable populations have a fixed gap in $v$, mix a small amount of each into successive points on the path from $q$ to $p$. Choose the steps so the mixed values of $v$ match exactly. This would make the endpoints give identical decisions even at small dilution. The [finite chain argument](../Rati/Learning/ScalarMixture.lean) also works along convergent sequences with a persistent gap. It forces continuity, the displayed equivalence and uniqueness. Applying uniqueness to subsequences gives ordinary pointwise convergence.
4. **Return to individuals.** The score is $g(x)=v(\delta_x)$. Any [continuous affine statistic](../RatiSLT/PopulationAffine.lean) on these probability measures equals its mean on point masses. Finite projections of the graph are compact and convex. Integrating the projected graph at the point masses puts the corresponding barycenter in the same graph. Finitely many continuous tests control the target to any prescribed tolerance.

Steps 1–3 only require a continuous operation of mixing parameters, an affine scalar at each stage, continuous outcome probabilities, and equal scalar values giving identical observation laws. They apply beyond surveys. Step 4 uses the compact metric space of types and its Borel probability measures.

## How to build an adequate question

If available record laws agree for two populations, they still agree after mixing both with any common background. The same holds for any set of available moments. So if these observations determine $F$, the test above shows that they also determine $v$.

For histories, approximate the desired mean with a [score of a finite prefix](../RatiSLT/MeanLinks.lean). For fresh panels, each available moment has its own [calibrated majority test](../RatiSLT/BatchLinkBudget.lean). To use several tests in one question, work to a fixed tolerance.

* Compactness selects finitely many tests that control the mean to that tolerance. The feasible graph of their values and the desired mean is convex. [Separation of that graph from its vertical translate](../Rati/Learning/AffineScores.lean) gives an affine combination with the required accuracy.
* [Combine the individual scores](../Rati/Learning/BinaryScores.lean) on a single person's record. The score width can be made arbitrarily small relative to $\sqrt S$ for the desired precision.
* Rescale the score to $[0,1]$. Use it as the probability of sending one. The [receiver](../Rati/Learning/BinaryCommon.lean) corrects for the links and the scaling. Increase precision sufficiently slowly.

In particular, every continuous population **mean** that can be learned by an adaptive survey on a fresh panel can be learned uniformly with one common randomized question. This is an existence result. For two actions the [worked example](SLT_GATE.md) also gives a concrete table and its cost in random draws.

Run `lake build RatiSLT.CommonDecisions RatiSLT.BatchCommon RatiSLT.BatchVariance RatiSLTExamples.TwoActionGate`. The combined axiom check is `bash tools/check_slt.sh`.
