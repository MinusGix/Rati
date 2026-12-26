# Recovering noisy parity from a table

The [Lean example](../examples/Condensation.lean) starts with these counts. The row and column names carry no bit labels.

| | A | B | C | Total |
|---|---:|---:|---:|---:|
| I | 3 | 24 | 3 | 30 |
| II | 4 | 2 | 4 | 10 |
| III | 8 | 4 | 8 | 20 |
| Total | 15 | 30 | 15 | 60 |

The two recovered row classes are I and {II, III}. The column classes are B and {A, C}. Match I with B. The recovered bits disagree on $12$ of the $60$ observations, so $p=1/5$. Adding one count to the largest cell breaks the exact model, but a covariance fit still recovers both bits on all nine cells.

Run `lake env lean examples/Condensation.lean`. The example checks the exact claims in the kernel and also prints

```text
(true, 1 / 5, false)
(1 / 5, 1465 / 7442, 2)
```

The first line gives acceptance, recovered noise and rejection after changing 24 to 25. The second gives the two fitted noise values and the number of maximizing row assignments after that change.

## Exact recognition

For each occupied row $i$ and column $j$, divide the joint probability by the product of the marginals. With total weight $N$ and row and column totals $r_i,c_j$, this gives
$$
L_{ij}=\frac{N n_{ij}}{r_i c_j}.
$$
Retain unoccupied joint cells. A zero there can disprove the model. For the displayed table,
$$
L=\begin{pmatrix}
0.4&1.6&0.4\\
1.6&0.4&1.6\\
1.6&0.4&1.6
\end{pmatrix}.
$$

1. Choose any occupied reference cell $(u,v)$. Set $\hat p=(1-|L_{uv}-1|)/2$.
2. Give column $v$ bit one. Row $i$ gets bit one if $L_{iv}>1$. Column $j$ gets bit one if the comparisons $L_{uj}>1$ and $L_{uv}>1$ agree.
3. Check $0<\hat p<1/2$. Check every cell against $2(1-\hat p)$ on equal bits and $2\hat p$ on unequal bits.

[`Weights.parity_iff`](../Rati/Condensation/ParityCheck.lean) proves that acceptance is necessary and sufficient for an [experiment](../Rati/Condensation/ParityRefinement.lean) with two locally readable fair bits, disagreement probability $p$ and no extra mutual information in the full reports. Even fairness follows from the pattern. A column has mean likelihood one under the row marginal, so the two classes must each have mass one half. The same applies to rows. The [proof](../Rati/Condensation/ParityLikelihood.lean) uses the [forecast partitions](CONDENSATION_FORECASTS.md) to certify the information claim.

The [noise is unique](../Rati/Condensation/ParityRecognition.lean). Both bit assignments are unique up to a simultaneous flip. The two equal-forecast partitions are exactly the bits. For rational counts [`diagnose`](../Rati/Condensation/ParityRational.lean) also identifies the best private cost via the [pinning formula](PARITY_PINNING.md). The fixed experiment has strictly higher cost exactly when $p>p_\star$. This is a theorem about the real optimum. The executable check itself only uses rational arithmetic.

## Fitting a table with errors

Exact equality is demanding on a sample. An alternative works directly with the joint distribution $P$. Assign signs $f(i),g(j)\in\{-1,1\}$ to rows and columns and maximize
$$
C_P(f,g)=\mathbb E_P[fg]-\mathbb E_P[f]\mathbb E_P[g].
$$
For a fixed $f$, form each column sum $s_j=\sum_i P(i,j)(f(i)-\mathbb E_P[f])$. Choose $g(j)$ to make $g(j)s_j$ nonnegative. The best score is $\sum_j |s_j|$. [`Weights.winners` and `Weights.complete`](../Rati/Condensation/ParityScan.lean) implement this rule. Only the row assignments are enumerated. There are eight in the example. For many distinct rows this search is exponential.

**Why this works.** Let $A,B$ be the true signs, $\rho=1-2p$. The likelihood is $1+\rho AB$. Consequently for arbitrary real functions $f,g$ of their own reports,
$$
C_P(f,g)=\rho\,\mathbb E_P[fA]\,\mathbb E_P[gB].
$$
This [rank-one covariance formula](../Rati/Condensation/ParityCovariance.lean) extends the [spectral calculation](../Rati/Condensation/ParitySpectrum.lean) beyond the original four-valued instruments. For binary signs the maximum is $\rho$. If the two sign error probabilities are $a,b$, the score gap is $2\rho(a+b-2ab)$. After one simultaneous flip if necessary, $a+b\le1$, and the gap is at least $\rho(a+b)$. See [ParityAlignment](../Rati/Condensation/ParityAlignment.lean) and [ParityScore](../Rati/Condensation/ParityScore.lean).

**Guarantee from the joint table.** Suppose the true law $P$ is a noisy parity refinement, but a fitted rule maximizes covariance on an arbitrary table $Q$ on the same finite alphabet. Let $\delta=\tfrac12\sum_{ij}|P(i,j)-Q(i,j)|$. Write $\hat p=(1-\max C_Q)/2$. Then
$$
|\hat p-p|\le 2\delta,\qquad
\Pr_P[\hat A\ne A]+\Pr_P[\hat B\ne B]\le \frac{8\delta}{1-2p}
$$
after a common orientation. In fact every individual report with marginal probability above $8\delta/(1-2p)$ gets the correct bit. No division by an estimated marginal is needed. The [distance proof](../Rati/Condensation/ParityScoreDistance.lean) centers one test at its mean under $P$ and the other at its mean under $Q$. The difference of scores becomes a difference of expectations of a test of range at most four. It uses [Rati's total variation bound](../Rati/Learning/Minimax.lean). [ParityEstimator](../Rati/Condensation/ParityEstimator.lean) also allows a known error in maximizing the score.

## If the table is a sample

For $N$ independent pairs, the same estimator has [finite-sample guarantees](PARITY_SAMPLING.md) for recovering both partitions and estimating $p$. On the 61-count input the [mask decision](../Rati/Condensation/ParitySampling.lean) returns `undecided` at failure tolerance $1/32$. The fit alone cannot rule out that the true population is on the gate side. The [lower bounds](LEARNING_COORDINATES.md) let the estimator use the full ordered sample.

## If the measurements are likelihood ratios

There are two other checked guarantees.

* [Reference row and column](../Rati/Condensation/ParityMargin.lean). Errors strictly below $1-2p$ on those entries preserve all bit decisions. Noise error is bounded by half the absolute error at the reference cell.
* [Average error](../Rati/Condensation/ParityStability.lean). Give each cell its weight under independent draws from the two true marginals. The mean absolute discrepancy between two candidate patterns with noise $p,q$ is exactly $2|p-q|+2(1-2\max(p,q))D$, where $D$ is the mass of cells with different signs. If the measured ratios have mean absolute error $\epsilon$ and the fitted pattern does at least as well as the truth up to $\eta$, both $2|\hat p-p|$ and $(1-2p)(a+b)$ are bounded by $2\epsilon+\eta$ after alignment.

These are deterministic guarantees given a bound on the measurement error. A high covariance alone does not establish the exact two-level pattern, and an estimated noise level by itself cannot certify a compression optimum. For the distinction between approximating and attaining an optimal score see [the rational obstruction](PARITY_RATIONAL.md).
