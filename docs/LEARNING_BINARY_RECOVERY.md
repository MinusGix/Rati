# The price of recovering a hidden bit stream

Two instruments report a tag and a noisy bit. At a fair input they give the **same uniform distribution** on six possible readings, the **same best guessing accuracy** of 75% and the **same link strength** of $3/8$. We would like a fresh sample of $N$ independent bits as if we had observed the population directly. The bias $t$ can be anywhere between zero and one half.

* The first instrument can do it with $3N$ readings.
* The second needs more than **every** fixed multiple of $N^2$.

Here is the [complete calculation](../Rati/Learning/BinaryEqualStrength.lean). Pick one of the three tags uniformly and report which one was chosen. At reliability $s$ report the correct bit with probability $(1+s)/2$, otherwise its opposite.

| Instrument | Tag 1 | Tag 2 | Tag 3 | Mean $s$ | Mean $s^2$ |
|---|---:|---:|---:|---:|---:|
| Sometimes exact | $1$ | $1/4$ | $1/4$ | $1/2$ | $3/8$ |
| Always uncertain | $0$ | $3/4$ | $3/4$ | $1/2$ | $3/8$ |

The first sometimes **certifies** a yes. No reading of the second can do that. This matters even when a yes has strictly positive probability in every population.

The distinction survives [any finite list of decisions chosen before seeing the two instruments](LEARNING_CERTIFICATE_TESTS.md), still with six labels. An escalating false-claim penalty gives an exact stopping test for a given instrument.

## A test for any finite measurement

Draw the hidden bit afresh on every trial, with true probability $t$. The fixed measurement has distribution $P$ on a false input and $Q$ on a true input. Hence one reading has law $P_t=(1-t)P+tQ$. Possible biases form an interval with endpoints $0\le a<b\le1$. Either, both or neither endpoint may be attained.

One randomized simulator gets $M$ independent readings. It must make the **joint law** of $N$ outputs close to $\mathrm{Bernoulli}(t)^{\otimes N}$ in total variation, uniformly in the unknown $t$. We assume $N\to\infty$. Recovery here means making fresh data. A user trying to identify the original sequence faces a different problem.

Compute

$$
J(t)=1-\sum_i\frac{P_i Q_i}{(1-t)P_i+tQ_i},
\qquad \eta=\min\{J(a),J(b)\},
$$

with a term of zero for a zero denominator. [BiasRange.recovery](../Rati/Learning/BinaryRecovery.lean) gives the following exhaustive list.

| Test | Necessary and sufficient for vanishing error |
|---|---|
| $P=Q$ | Impossible |
| $P\ne Q$, $\eta=0$ | $M/N^2\to\infty$ |
| $\eta>0$ | $\liminf M/N\ge1/\eta$ |

The last line includes equality. No limit of $M/N$ is needed. The measurement and the interval are fixed as the counts grow.

Three values have convenient interpretations.

* $J(0)=\sum_{i:P_i=0}Q_i$. When the bit is true, how often does the reading certify it?
* $J(1)=\sum_{i:Q_i=0}P_i$. The same question for a false bit.
* $J(1/2)=\Delta(P,Q)/2$. This is exactly the [link strength](../Rati/Learning/BinaryStrength.lean) of Rati's [survey theory](SLT_LINKS.md), the fraction of the variance of a fair bit explained by the reading.

For a full range of biases only the two certification probabilities matter. For a [parity archive](PARITY_DISAGREEMENTS.md) with $0<t<1/2$, take the smaller of the true certificate probability and the survey strength. These give $1/3$ and $0$ respectively for the two instruments above, after taking the minimum for each instrument.

## Why two numbers suffice

Compare any two biases $s,t$ using triangular discrimination $\Delta(A,B)=\sum_i(A_i-B_i)^2/(A_i+B_i)$, again omitting zero denominators. Let $U_t$ denote the unobserved bit law. An [exact identity](../Rati/Learning/BinaryMidpoint.lean) holds for the entire interval,

$$
\Delta(P_s,P_t)=
J\bigl((s+t)/2\bigr)\,\Delta(U_s,U_t).
$$

In the interior one can also write $J(t)=t(1-t)\sum_i (Q_i-P_i)^2/P_t(i)$. This is the ratio of the Fisher information in a reading to that in the bit. The reciprocal formula above is continuous right up to the endpoints. Each summand with positive numerator is convex in $t$, so [the fraction $J$ is concave](../Rati/Learning/BinaryFraction.lean). Every interior point is the midpoint of distinct attainable biases. Thus the worst comparison is approached at one end of the interval. [BinaryInterval](../Rati/Learning/BinaryInterval.lean) proves both directions.

For a general instrument the comparison of $\Delta$ can miss the [rare-event condition](LEARNING_RARE_EVENTS.md). Here it includes that condition. If $t$ can approach zero and $J(0)>0$, give weight $1/J(0)$ to every label impossible on a false input and zero to the rest. Its expectation is **exactly** $t$ throughout the interval. At the other end use the analogous score for a false bit. These bounded scores are why the [finite rate is achievable](../Rati/Learning/BinaryWitness.lean).

If $P\ne Q$, an interior fraction cannot vanish. Suppose instead $J(0)=0$. Compare biases $1/(4N)$ and $\epsilon/N$. Every symbol with positive $Q_i$ has positive $P_i$. The [second moment of the likelihood ratio](../Rati/Learning/BinaryMissing.lean) for a single reading is at most $1+C/N^2$. Thus for $M$ of order $N^2$ it stays bounded even for the entire input sample. A test for [at least one true bit](PARITY_DISAGREEMENTS.md#why-all-the-one-pair-optima-need-so-much-data) rules out vanishing simulation error. The same argument works at $J(1)=0$. In the other direction any label with $P_i\ne Q_i$ gives a real score of mean $t$ by rescaling its indicator. [Clipping and resampling](../Rati/Learning/QuadraticSupply.lean) then suffice when $M/N^2\to\infty$.

## What the test leaves out

The result concerns a **fixed** finite measurement applied independently to individual bits. A sensor chosen after earlier outputs, a joint encoder of many bits, or a link whose reliability changes with sample size needs separate analysis. On general mixture families the [binary simulation theorem](LEARNING_RARE_EVENTS.md) still settles every finite lower limiting rate, but the three-way classification above uses the particular laws $P_t$.

```sh
lake build Rati.Learning.BinaryRecovery Rati.Learning.BinaryEqualStrength
lake build Rati.Condensation.ParityFrozenMarkRate examples.CondensationAudit
```
