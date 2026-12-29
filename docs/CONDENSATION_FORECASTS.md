# Which distinctions in a report can we forget?

Take two readers. A report $x$ predicts a whole distribution of the other report. Merge two values of $x$ exactly when they predict the same distribution. Do the same on the other side.

This removes precisely the local detail that can be reconstructed using independent private randomness. In [noisy parity](PARITY_RECOVERY.md) the remaining reports are the two bits, even when neither bit has been named. The private distinctions can still matter. [Nine worlds suffice](CONDENSATION_PRIVATE.md) for an optimum that the four bit pairs alone cannot attain above the crossing.

Three quantities separate the roles of private detail and repetition. Use nats throughout.

| Cost | What the encoder can use | Effect of the merges |
|---|---|---|
| $V$ | The given reports, arbitrary finite extensions and decodable slots | Can increase, by at most a factor of three for a pair |
| $V_{\rm priv}$ | Also optimize the two independent private mask laws | Unchanged |
| $R$ | Limit of cost per pair on long independent words | Unchanged, even if the masks are optimized again at each length |

For any **imperfect** finite pair, $0<R<V_{\rm priv}\le V$. All three vanish together. The proofs are in [Forecast](../Rati/Condensation/Forecast.lean), [MaskValue](../Rati/Condensation/MaskValue.lean) and [MaskRate](../Rati/Condensation/MaskRate.lean).

If instead the user wants to preserve the value of later decisions, the [forecast memory theorem](LEARNING_FORECAST_MEMORY.md) quantifies what happens when two **nearby** predictions are merged. It also applies to predictions of a hidden state in a sequence of experiments.

## Read it off a table

Give each occupied row and column a name. Include zero cells in the rectangular table. Form
$$
L(x,y)=\frac{P(x,y)}{P_X(x)P_Y(y)}.
$$
Equal rows of $L$ have equal conditional distributions for $Y$, since the same column probability multiplies each entry. Equal columns work the same way. The [simultaneous merge test](../Rati/Condensation/ForecastLikelihood.lean) proves that a proposed local coarsening preserves mutual information exactly when each of its merges passes this test. Equivalently it preserves the entire matrix of likelihood ratios, pulled back to the original reports.

This gives a coarsest pair of local reports, unique as partitions of the support. Applying the operation again gives the same partitions. Adding private detail and repeating it also gives the same partitions. Values can be renamed, and the forecast vectors themselves can live in different spaces.

## Any finite family of readers

For reports $Y=(Y_i)_i$, each reader forecasts the **joint** report $Y_{-i}$ of all the others. Pairwise forecasts alone can miss information. For example, three fair bits with XOR zero have independent pairs, yet the other two bits together determine the first.

Let $X_i$ be a local function of $Y_i$. Write $T(Y)=\sum_i H(Y_i)-H(Y)$ for total correlation and put
$$
L_i=H(Y_{-i}\mid X_i)-H(Y_{-i}\mid Y_i),\qquad
\Delta=T(Y)-T(X).
$$
The [local information bounds](../Rati/Condensation/LocalInformation.lean) give $0\le L_i\le\Delta\le\sum_j L_j$. Each $L_i$ is the increase in expected logarithmic loss for predicting the others. The following tests are equivalent.

* $\Delta=0$.
* Every reader can still compute its old forecast from its coarsened report.
* Independent local draws from the coarsened reports reproduce the joint report law and preserve the old coarse readings. A final hidden draw may be used to simulate other details of the world.

[PredictiveReports](../Rati/Condensation/PredictiveReports.lean) combines the equality case for [posterior agreement](../Rati/Condensation/AgreementEntropy.lean) with the [simulation theorem](CONDENSATION_PRIVATE.md#why-this-covers-arbitrary-private-information). For every group of at least two readers the [exact common part](../Rati/Condensation/PredictivePart.lean) survives even as a partition of the original worlds. This need not hold for singleton groups.

**How much can private detail save?** For $m$ readers the checked comparison is
$$
V(Y)\le V(X)+\Delta,\qquad
V(X)\le(m+1)V(Y)+(m-1)\Delta.
$$
For the second inequality, keep all shared slots and replace private slots by the coarse reports. Every shared slot visible to $i$ is also visible to someone else. The excess of the other readers together therefore bounds its uncertainty given their reports. The [recovery inequality](../Rati/Condensation/PrivateRecovery.lean) pays this cost and $L_i$ when switching reader $i$ back to $X_i$. [PrivateBounds](../Rati/Condensation/PrivateBounds.lean) sums the resulting bounds. In particular, perfect condensation is invariant under private refinement for **any** finite number of readers. The factor $m+1$ is an upper bound on the possible improvement.

## A finite optimization for two readers

One encoder sees both refined reports. The intended readers decode their own reports exactly. A separate decision maker gets only the shared label and chooses an action. Fix $s$ real tests of the original pair and that action. The tests can record errors, utilities or probabilities of particular outcomes.

[`Private.Meets`](../Rati/Condensation/MaskFrontier.lean) asks for a budget and **exact** expected test values. It allows every finite extension and every local refinement preserving mutual information. For any feasible choice the following suffice.

| Requirement | Independent outcomes per reader with different laws | Independent draws from the same law |
|---|---:|---:|
| Cost alone | 3 | 5 |
| Cost and $s$ tests | $s+3$ | $2s+5$ |

These are support bounds. The two draws remain independent even in the last column. The optimum for one noisy parity pair has [smaller sharp bounds](PARITY_EQUALITY.md).

1. [Simulate the refinement](../Rati/Condensation/MaskReduction.lean). Hand the extra seed to the first reader as part of its mask. This preserves the original readings and decision losses and can only lower cost. The resulting shared label is deterministic.
2. [Reweight one mask](../Rati/Condensation/MaskMoments.lean). Preserve normalization, two expected log charges and the $s$ tests, while letting one more charge decrease. The old conditional probabilities still give upper bounds on the new conditional entropies. [Repeat on the other side](../Rati/Condensation/MaskRows.lean).
3. If a common law is required, [couple the two small laws](../Rati/Condensation/MaskCoupling.lean) on at most the sum of their support sizes minus one. Use the first coordinate of one draw and the second coordinate of a fresh independent draw.

For finite action and test sets [`meets_at`](../Rati/Condensation/MaskTable.lean) gives a compact description. On a fixed finite report alphabet pad the probability table with zeros, add the two small masks and enumerate assignments of a shared cell name and action to every position. Vary the mask weights over two closed simplices. A budget is feasible precisely when some resulting point has at most that cost and the requested test values. Every feasible closed constraint on the test vector admits a cheapest code.

Allowing another private refinement leaves [the entire region unchanged](../Rati/Condensation/MaskTransfer.lean) when tests evaluate the **original** reports. A test about a discarded mask itself need not survive. For the different operation of taking long words, see [the limiting decision region](CONDENSATION_DECISIONS.md).

## Replacing real probabilities with finite randomness

[`Law.approximate`](../Rati/Condensation/RoundLaw.lean) groups the atoms of any finite source into a prescribed list of bins. If each atom has mass below $\delta$, the mass in each bin can be made accurate to within $\delta$, including bins targeted at zero. Minimize the sum of squared discrepancies. Moving one atom from an overfull bin to an underfull bin would help if their discrepancy gap exceeded the atom's mass.

[`uniform_round`](../Rati/Condensation/MaskUniform.lean) combines that rounding with joint continuity of all the finite plans. For a fixed observation alphabet, finite actions, tests and tolerance $\epsilon>0$, one $\delta>0$ suffices for **all** source laws and all feasible plans. Change the source table by less than $\delta$ in each cell and use any two independent masks with atoms smaller than $\delta$. A deterministic label achieves the old budget plus $\epsilon$ and changes every expected test by less than $\epsilon$. Only the encoder needs to use the bins. The readers still recover their actual reports.

Thus [the private minimum is uniformly continuous](../Rati/Condensation/MaskContinuity.lean) in the original table, including the faces where cells vanish. If source tables converge and the largest private atoms tend to zero, [the best costs converge](../Rati/Condensation/MaskDiffuse.lean) to $V_{\rm priv}$ of the limiting table. Repeating any two nonconstant finite random sources independently gives a [nonincreasing sequence of costs](../Rati/Condensation/MaskCoins.lean) converging to that infimum. For rational noisy parity, [finite attainment can fail](PARITY_RATIONAL.md).

The continuity proofs give existence of a common tolerance. They do not give a numerical draw count, an efficient search over partitions or exact preservation of constraints during rounding. All support reductions before rounding use real probabilities and preserve the requested expectations exactly.
