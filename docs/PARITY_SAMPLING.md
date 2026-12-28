# Can a sample tell us whether private masks help?

A table can be the entire population or a sample from it. The [nine-cell example](PARITY_RECOVERY.md) illustrates why that distinction matters. If the original 60 counts give the exact law, the recovered noise is $1/5$ and [optimized independent masks help](PARITY_THRESHOLD.md). If we see 61 draws with one more count in the largest cell, the exact pattern fails. The fitted noise is about $0.197$. There is still too little evidence for the test below to choose a side.

We assume independent observations from the same finite [noisy parity experiment](../Rati/Condensation/ParityRefinement.lean). Each reader can recover its own fair bit. Their disagreement probability is $0<p<1/2$, and the full reports carry no extra mutual information. The learner sees just the two reports. In particular, the sample can miss whole rows. A good fit does not verify the population assumption.

## A decision with an error guarantee

For a **fixed** sample size $N>0$, set the failure tolerance $2^{-k}$ in advance. Feed the ordered pairs to `Fit.assess k`. It maximizes signed covariance by [rational row search](../Rati/Condensation/ParityScan.lean) and returns one of three answers. The question is whether **some** choice of independent finite masks strictly improves on the fair binary minimum for **one** pair.

* `helps` means $p>p_\star$.
* `noGain` means $p\le p_\star$.
* `undecided` makes neither claim.

[`assess_error`](../Rati/Condensation/ParitySampling.lean) proves the probability of a wrong definite answer is at most $2^{-k}$. This is unconditional over samples from a fixed qualifying population. Conditioning on a definite answer can change the error probability. For repeated inspections with a prespecified confidence level use the [stream monitor](#checking-an-unbounded-stream).

If the counted observations have already been fitted, `Fit.screen d N k pHat` takes the same decision from the fit. Here $d$ is the size of the common report alphabet for each reader. Fix it before sampling. For a valid guarantee, `pHat` must come from a maximizing assignment for those observations. The [Lean examples](../examples/Condensation.lean) check the arithmetic for $d=3$, $k=5$.

| Number of observations | Fitted noise | Answer |
|---:|---:|---|
| 61 | $1465/7442$ | undecided |
| 20,000 | $1/5$ | helps |
| 40,000 | $1/10$ | no gain |
| 10,000,000 | $159/1000$ | undecided |

Each row is a separate input. Duplicating a small data set never increases the number of independent observations.

Let $[L,U]$ be the [certified bracket](../Rati/Condensation/ParityPeakCertificate.lean) for $p_\star$, centered at $0.15895568287411615723$ with radius $10^{-18}$. For $2\widehat p=1-\max C_{\rm sample}$ use the two radii
$$
r_+=\sqrt{\frac{4(k+2)}{N}},\qquad
r_-=\sqrt{\frac{9(2d+k+3)}{N}}.
$$
Give `helps` if $\widehat p-U\ge r_+$ and `noGain` if $L-\widehat p\ge r_-$. Use a radius only if it is at most one. [The executable rule](../Rati/Condensation/ParityScreen.lean) squares the comparisons and uses rational arithmetic.

Why are the radii different? If the fitted noise is too high, even the true bit maps scored too low. This takes a tail bound on one fixed rule. If the fitted noise is too low, **some** rule scored too high, so we pay for the search. [ParityNoiseTail](../Rati/Condensation/ParityNoiseTail.lean) proves both estimates. When $r_-\le1$ and either $p+2r_-\le L$ or $U+2r_-\le p$, [`decisive`](../Rati/Condensation/ParitySeparate.lean) bounds the chance of *either* a wrong answer *or* abstention by $2^{-k}$. This single-sample test uses the fixed bracket. The repeated test below refines it as the sample grows.

## Checking an unbounded stream

Fix $k$ once. At sample size $N$, call [`Fit.watch k N w`](../Rati/Condensation/ParityWatch.lean) on the ordered observations `w`. The result is `none`, `some true` for improvement or `some false` for no gain. You may stop on the first definite answer. [`watch_safe` and `watch_first`](../Rati/Condensation/ParityWatch.lean) bound the probability of **ever giving a wrong answer** by $2^{-k}$.

At check $j=0,1,\ldots$ the monitor sees the first $2^j$ reports and asks for

$$
k_j=k+\left\lceil\log_2((j+1)(j+2))\right\rceil .
$$

It keeps the latest result between checks. The [integer precision rule](../Rati/Learning/SequentialBudget.lean) ensures $\sum_j 2^{-k_j}\le 2^{-k}$. The prefixes may overlap. Reusing `assess k` unchanged at each check has no such guarantee.

The [integer histogram](../Rati/Condensation/ParityHistogram.lean) includes empty cells. Within each column, multiply each row sign by $N$, subtract the total signed row count, and sum with the cell counts as weights. The sum of absolute column totals divided by $N^2$ is the row assignment's score. [`countFit_eq`](../Rati/Condensation/ParityIntegerFit.lean) proves exact equality with `fitNoise`, so the fixed enclosure test at each check returns the answer of `assess` at the adjusted precision.

The [executable examples](../examples/Condensation.lean) use balanced Boolean rows with a flip in both positions of every fourth or every thirty-second pair. With $k=5$, the first input waits at 1,024 and reports improvement at 8,192. The second waits at 8,192 and reports no gain at 16,384. These deterministic inputs check the implementation. The probability guarantee assumes independent draws from the population.

At $N=2^j$ the [threshold enclosure](PARITY_PEAK.md#arbitrary-precision) has width at most $2^{-j}=1/N$. The fixed bracket already suffices for $j\le58$. Thereafter the monitor computes as many digits as needed. For **every** $p\ne p_\star$, [`watch_stops`](../Rati/Condensation/ParityWatch.lean) proves almost-sure termination with an exponential tail in the number of observations. This includes all non-ties inside the fixed bracket. The probability of failing to deliver the correct first answer is at most $2^{-k}$.

The lower-level [`monitor`](../Rati/Condensation/ParityMonitor.lean) accepts any schedule of certified rational enclosures. Safety holds for every schedule. [`monitor_fixed`](../Rati/Condensation/ParityMonitorTail.lean) only promises termination outside $[L,U]$.

## Why abstention is necessary

Even a randomized procedure with access to both hidden bit maps and all details of the sampled worlds faces a limit. Suppose it has error at most $\delta$ at every noise in the family obtained by varying only the disagreement probability. Then
$$
\Pr_p(\text{undecided})\ \ge\
1-2\delta-2\sqrt{N}\,|p-p_\star|.
$$

[`abstain` and `at_crossing`](../Rati/Condensation/ParityAbstention.lean) give the general bound and its consequence for `assess`. At the crossing the procedure returns `undecided` at least $15/16$ of the time when $k=5$, at every finite sample size.

1. [Vary the source](../Rati/Condensation/ParityVary.lean) by keeping the world law conditional on the disagreement indicator and changing just its probability. Every local report keeps its original marginal distribution. The new experiment still meets all parity assumptions.
2. The full sample and the sequence of disagreement indicators are Blackwell equivalent **for this family with fixed bit maps**. One direction reads the indicators. The reverse direction uses the same conditional sampler at every parameter. [ChangePrior](../Rati/Condensation/ChangePrior.lean) proves this for any finite marginal and identifies the relative entropy exactly.
3. [ParityTesting](../Rati/Condensation/ParityTesting.lean) uses [Rati's Pinsker inequality](../Rati/Learning/Minimax.lean). Changing $p$ to $q\ge p_\star$ changes acceptance probability by at most $2\sqrt N |p-q|$. At the crossing a `helps` answer is wrong. Approach it from above, where `noGain` is wrong. Both answers therefore have probability at most $\delta$ at the crossing. The same argument gives the displayed bound away from the crossing.

The theorem concerns a test with uniform error control. A procedure promised in advance that $p=p_\star$ can simply return `noGain`.

## Deciding at every fixed population

Suppose the learner must name a side and we are willing to let the required sample size depend on the population. In this question the threshold is the **exact** $p_\star$, and ties count as `noGain`.

Fix a finite report alphabet that admits a noisy parity population. Allow the hidden world set, law, bit maps and report maps to vary. The learner sees just the two report names per observation. [`mask_uniform`, `mask_rates` and `slow_at_crossing`](../Rati/Condensation/ParityLearnability.lean) prove all of the following.

* At each fixed sample size the best probability of a correct answer guaranteed over all populations is exactly $1/2$. Randomization and the option to abstain cannot raise it.
* One deterministic decision from empirical report frequencies has error tending to zero at every fixed population. For every $p\ne p_\star$ it is eventually exponentially accurate.
* At $p=p_\star$, every procedure consistent over this model has error eventually greater than $b^N$ for **every** $0<b<1$. For any chosen $g(N)\to\infty$ with $g(N)/N\to0$, a procedure as in the previous bullet can still achieve error at most $2d^2\exp(-g(N))$ eventually at each population. The starting time can vary with the population.

The two answers meet at the crossing, which accounts for the fixed-sample limit. The [population statistic](../Rati/Condensation/ParityPopulation.lean) is half of one minus the maximum signed covariance. This is continuous in the report table because the maximum runs over finitely many continuous scores. Varying the noise gives a continuous family through each population with unchanged support. The [classification theorem](LEARNING_CLASSIFICATION.md#where-can-the-error-decay-exponentially) then transfers both the upper and lower bounds, including when some report names have zero probability.

### The tie on one infinite stream

[`mask_stabilizes`](../Rati/Condensation/ParityStopping.lean) gives a predictor that eventually makes no more mistakes, almost surely at each population. Its last mistake has an exponential tail exactly away from $p_\star$. At the tie it eventually says `false`. There is no observable signal that the last revision has taken place.

For a procedure that must control wrong answers simultaneously over time, [`mask_coverage`](../Rati/Condensation/ParityStopping.lean) gives a different conclusion. With error budget $\delta$ it has probability at most $2\delta$ of **ever** answering at the crossing. At $\delta=1/32$ at least $15/16$ of the streams must remain unanswered forever. [`mask_stopping`](../Rati/Condensation/ParityStopping.lean) gives one procedure for each positive budget with an exponential stopping tail at every $p\ne p_\star$. With zero error [`mask_no_exact`](../Rati/Condensation/ParityStopping.lean) forces silence everywhere because one can vary the noise across the transition without changing the support of the report law.

Now keep observing even after a definite answer. [`watch_stabilizes`](../Rati/Condensation/ParityWatch.lean) proves that **the same executable display eventually distinguishes three cases** almost surely.

| Noise | Eventual display | Interpretation |
| --- | --- | --- |
| $p<p_\star$ | `some false` | No gain |
| $p=p_\star$ | `none` | Wait |
| $p>p_\star$ | `some true` | Strict gain |

At equality the probability of **any** definite answer at or after $2^J$ observations is at most $2^{1-k}/(J+1)$. Suppress earlier answers and apply the coverage bound to the [remaining budget](../Rati/Learning/RemainingBudget.lean). The limit is zero. [`watch_last_error`](../Rati/Condensation/ParityWatch.lean) gives an exponential tail for the last display error exactly away from equality.

Silence at a particular time cannot certify a tie. For a revisable Boolean prediction, `Fit.predict` counts silence as no gain. For a final decision, `Fit.watch` requires a definite answer. The general existence proof for arbitrarily prescribed sublinear exponents uses classical choice. See the [general stopping criteria](LEARNING_STOPPING.md) and the contrasting case of [learning a tag's exact order](CONDENSATION_LEARNING.md).

## Learning the two partitions

Write $\rho=1-2p$ and let $s$ be the sum of the two population bit error probabilities, minimized over one simultaneous flip. If there are ties, all the upper bounds below hold for every maximizing fit at once.

| Goal | Bound on probability of failure | Lean |
|---|---|---|
| $s<t$, with $0<t\le1$ | $5\cdot 4^d\exp(-N\rho^2t/256)$ | [fast](../Rati/Condensation/ParityFast.lean) |
| $s<t$ and $\lvert\widehat p-p\rvert<u+\rho t/8$, with $0<u\le1$ | The preceding bound plus $4\exp(-Nu^2/4)$ | [confidence](../Rati/Condensation/ParityConfidence.lean) |
| Every occupied label correct, if each has marginal mass at least $m$ | $20d\exp(-N\rho^2m/256)$ | [exact_minimum](../Rati/Condensation/ParityExactTail.lean) |

The bounds can exceed one, in which case they give no information. No independence of the fitted labels and the data used for selection is assumed. The [deterministic total variation result](PARITY_RECOVERY.md#fitting-a-table-with-errors) is still useful when errors are systematic.

**Why the $1/N$ rate for bit error?** The population covariance gap is at least $\rho s$. A competing rule differs from the truth on only a fraction at most $s$ of the worlds. Its score comparison can therefore be estimated more accurately as $s$ decreases.

In detail, let $A,B$ be the two true signs, $f,g$ the proposed signs after alignment, $D$ the number of wrong bits in a draw and $m_g=\mathbb E[g]$. Use the single-observation variable
$$
Z=fg-AB-(f-A)m_g+\rho D/4.
$$
When the empirical means of $g$ and $A$ are within $\rho/8$ of their expectations, the empirical mean of $Z$ bounds the measured covariance advantage from above. [ParityContrast](../Rati/Condensation/ParityContrast.lean) proves $|Z|\le5$, $\mathbb E[Z]\le-3\rho s/4$ and $\mathbb E[Z^2]\le25s$. With tilt $\rho/64$, [an exponential moment estimate](../Rati/Condensation/SampleTail.lean) gives [the tail for a fixed candidate](../Rati/Condensation/ParityDeviation.lean). Sum over the $4^d$ choices for the two maps.

**Why exact recovery can be faster than this union suggests.** Each wrong label costs its own marginal mass. Index the competing rules by the [set of reports they change](../Rati/Condensation/ParityWrongSet.lean). With $m_j$ the mass of an occupied row or column, [`exact_tail`](../Rati/Condensation/ParityExactTail.lean) gives
$$
\Pr(\text{some maximizing rule fails exact recovery}) \le
5\left[\prod_{j:m_j>0}(1+\exp(-N\rho^2m_j/256))-1\right].
$$
For a balanced alphabet this gives sample size of order $d\log(d/\delta)/\rho^2$ for failure probability $\delta$. An unseen but possible report counts. A name absent from the population contributes nothing.

[Matching lower bounds](LEARNING_COORDINATES.md) explain the logarithm for exact recovery and why the worst-case bit error cannot decay faster in $N$ without further assumptions. The constants in these results have room for improvement. The search over row assignments is exponential in $d$.
