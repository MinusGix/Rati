# Weaker evidence can take more space

An observer watches a demonstrator whose immediate reward gap is 2, 3 or 4. The first two actions nominate one gap at random. Later action probabilities depend on whether the nomination is right. The signal strength decays like $(n+1)^{-\alpha}$. Each day the observer can read the whole history, then save a single label.

How much does the observer need to save for another scientist? The entries count possible labels. A record with one label conveys nothing.

| Strength of the follow-up | All learnable facts | All reliable choices | All bounded decision values |
|---|---:|---:|---:|
| $0<\alpha\le1/2$ | 1 | 3 | 6 |
| $\alpha>1/2$ | 1 | 1 | Any size tending to infinity |

In the [first row](CONDENSATION_RECORDS.md) the question about the nominee is eventually resolved. A negative answer leaves two possible gaps, and **which two** depends on the nomination. No nonconstant fact about the reward is always recoverable. One can still reliably rule out a wrong gap. Six distinct limiting posteriors describe the three negative and three positive answers.

In the **second row** each gap remains possible. Every reliable choice already has an action acceptable under all three gaps. Yet the history keeps shifting their relative probabilities. Almost surely the limiting posterior misses any prescribed countable list of forecasts. A bounded alphabet discards some of that information even when its meaning is allowed to change every day.

[`storage_threshold`](../RatiSLTExamples/ExclusionThreshold.lean) proves the exact requirement for preserving decision values with error tending to zero. In the first row, six or more labels must be available **eventually**. In the second, for each fixed $m$ there is a positive error floor at all sufficiently late horizons for every encoder with at most $m$ labels. An alphabet that grows on alternate days and drops back to six on the other days fails. Arbitrarily slow growth to infinity suffices, even deterministically. A streaming algorithm that only sees yesterday's label and today's new action has a separate working-memory problem.

## One forecast measures all the lost value

Consider any finite set of states, an observation $Y$ from an experiment $K$, and a possibly randomized summary $M$ produced by an encoder $G$. Choose **one** prior $\pi$ giving each state at least $c>0$ probability. Let $p_Y$ and $p_M$ be the respective posteriors. For the [quadratic forecasting task](LEARNING_DECISION_TESTS.md), the optimal score lost by saving $M$ is exactly

$$
\Delta_\pi(K,G) = \frac12\mathbb E_\pi\|p_Y-p_M\|_2^2 .
$$

The [identity](../Rati/Learning/ForecastLoss.lean) allows randomization and zero-probability observations. Compare it with $D=\delta(G\circ K,K)$, the largest loss of optimal expected reward across **all** priors and finite tasks with payoffs in $[0,1]$. The [reconstruction bound](../Rati/Learning/ForecastRecovery.lean) is

$$
2c^2D^2 \le \Delta_\pi(K,G) \le D .
$$

To simulate the observation, draw from its conditional distribution given the saved label under $\pi$. For each state the row error is controlled by the average change in the corresponding posterior coordinate divided by twice its prior probability. This explains why a rare state costs more. The constants are independent of both observation alphabets and of the separation between forecast values.

For a fixed list of $m$ forecasts the best encoder sends the closest one. For a fixed encoder the best forecast on a label is its posterior. Thus the minimum quadratic loss, including over randomized encoders, is

$$
B_m=\frac12\min_{q_1,\ldots,q_m}\mathbb E_\pi\min_j\|p_Y-q_j\|_2^2.
$$

[A deterministic encoder attains it](../Rati/Learning/ForecastStorage.lean). Every encoder with $m$ labels has $D\ge B_m$. Some deterministic one has $D\le\sqrt{B_m/2}/c$. The two objectives agree on whether information loss tends to zero. Their exact minimizing encoders can differ. For two states the [sharp worst-case price](LEARNING_TWO_STATE_RECORDS.md) of preserving all values falls from $1/(m-1+\sqrt2)^2$ to $1/(2m^2)$ when the encoder may randomize.

## When the observations keep changing

The posterior lies in a compact simplex of fixed dimension. A finite list can cover this simplex to any desired precision. Consequently **for every sequence of finite observations about the same finite states**, however large the histories become, [any diverging alphabet suffices](../Rati/Learning/ForecastGrowing.lean).

For a fixed alphabet, [taking the best list commutes with the limit](../Rati/Learning/ForecastLimit.lean) under convergence of the distortion for each list. Uniform continuity in the list and compactness prevent a moving list from evading the lower bound. Two cases are useful.

* If the experiments approach a [finite limiting experiment](../Rati/Learning/ForecastFinite.lean), count its distinct posteriors on positive-probability signals.
* For [binary feedback histories](../RatiSLT/ValueRecord.lean) and a finite hypothesis family, count the limiting posteriors up to probability zero. A list must work almost surely under **each** true hypothesis. If no finite list works, a diverging alphabet is necessary and sufficient.

There is also a connection to [removing private distinctions](CONDENSATION_FORECASTS.md). When the state of interest is another reader's report, the posterior is precisely a forecast of that report. Equal forecasts can be merged without loss of predictive value. The original local detail may still help the joint encoder pay a smaller condensation price.

## Why the residual forecast has no atoms

On a fixed nomination branch, write $d_n=(n+1)^{-\alpha}$ and $a_i$ for the response coefficient under hypothesis $i$. For a correct nomination $a_i=1/2$ and otherwise $a_i=1/4$. The [log odds of the next action](SLT_OPTIMAL_ACTIONS.md) are $2d_n a_i$.

For $\alpha>1/2$ the sum of the squared probes is finite. The law on streams under each hypothesis has [the same null events](../RatiSLT/FollowupResidual.lean) as a stream of independent fair coins. All posterior coordinates therefore survive. Choose two hypotheses with different coefficients on the branch. Flipping a single sufficiently late action changes their [limiting log posterior odds](../RatiSLT/FollowupOdds.lean) by exactly

$$
\pm 2d_n(a_i-a_j).
$$

This is nonzero and tends to zero. Fix a target value $z$. If the original log odds equal $z$, every such flip moves them off it. If they differ from $z$, all sufficiently late flips leave them off it. Thus the indicator of hitting $z$ after a flip tends to zero almost surely. Under fair coins every individual flip preserves the law. The [probability of hitting $z$](../RatiSLT/DiffuseOdds.lean) must itself be zero. Equivalence transfers the conclusion to every true hypothesis. A countable union gives the [forecast obstruction](../RatiSLT/ResidualGap.lean).

## One demonstrator and a population

A separate [saturating response model](SLT_RESPONSE.md) gives the same warning about exact identification. Write $x$ for reward and $y$ for discount-error amplitude, and assume $y>0$ with bounded coefficients $P=xy$ and $Q=xy^2$. One person's action stream reveals both coefficients for $0<\alpha\le1/4$, just the product as exact information for $1/4<\alpha\le1/2$, and only constants for faster decay. For a score of $(P,Q)$ still uncertain given that exact information, the full stream nevertheless gives strictly lower squared error, still positive.

Across a population the question changes. Equality of the laws of **every finite action record**, with one person sampled for the whole record, is equivalent to equality of the joint laws of $(P,Q)$ for every $\alpha>0$. This [population theorem](SLT_POPULATION.md) identifies the reward law under the stated hypotheses. It supplies neither a uniform sample size nor recovery of an individual from one history. The [precision result](SLT_PRECISION.md) illustrates how severe the individual obstruction can be under a joint density.

For an independent [panel](SLT_PANELS.md) of people drawn from a population on a compact parameter set, the records can be reduced to [one bit per person](SLT_ONE_BIT.md). Even infinitely many identical binary questions can be insufficient. The list of questions, [quality of each reporting channel](SLT_LINKS.md) and lengths of the original records all matter.

Run `lake build Rati.Learning.ForecastFinite RatiSLTExamples.ExclusionThreshold RatiSLTExamples.PopulationValue`. The [three budget guide](CONDENSATION_RECORDS.md) gives the corresponding tests for facts and reliable choices.
