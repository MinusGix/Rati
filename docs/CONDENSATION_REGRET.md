# One archive before the weights are known

Suppose the labs choose how much each bill matters **after** designing the archive. For every weighting, compare the bill with the [best price for that weighting](CONDENSATION_WEIGHTS.md). How much can one file lose?

At exact simulation the answer per sample is **the ordinary two-reader rate after giving both labs the same output of the requested instrument**. A graph test tells us whether this price vanishes for every law.

## What is being compared?

Let $Z$ have law $P$, let $X_0,X_1$ be its reports, and sample $D$ from the channel $K$ given $Z$. The three bills are the excesses for each individual and for their union. Write $W_w(P,t)$ for the optimal weighted excess per sample at tolerance $t$. Let $d_A(P,t)$ be the minimum for coalition $A$ alone. If a length-$n$ file incurs excesses $b_A$, its worst regret is

$$
\max_w \bigl(w\cdot b-nW_w(P,t)\bigr)
=\max_A \bigl(b_A-n d_A(P,t)\bigr).
$$

Indeed $W_w\ge w\cdot d$, and each single coalition is an allowed weighting. The [identity](../Rati/Condensation/RegretWord.lean) holds for any tolerance. The comparator is the one-letter rate multiplied by $n$. A weighting chosen in advance can [attain it within a logarithmic fee](CONDENSATION_WEIGHTS.md#what-the-universal-file-pays).

## The exact price

At $t=0$ the [disclosure identity](CONDENSATION_DISCLOSURE.md) gives $d_A=I(Z;D\mid X_A)$. The whole feasible region is the vector $d$ plus the ordinary region for $Y_i=(X_i,D)$ on the joint source $(Z,D)$. Subtracting the three floors therefore leaves the ordinary minimax problem. Write $r(Y)$ for its value.

* The [unique optimal budget vector](../Rati/Condensation/RegretCenter.lean) has entries $d_A+r(Y)$. The largest absolute bill is a [different objective](CONDENSATION_MINIMAX.md).
* [Every exact code](../Rati/Condensation/RegretWord.lean) has worst regret at least $nr(Y)$, including randomized encoders that know the law.
* [One deterministic table per length](../Rati/Condensation/RegretArchive.lean), chosen before the law and weights, achieves $nr(Y)+O_{P,K}(\log(n+1))$ or better. The same overhead is $o(\sqrt n)$ uniformly over laws and channels on the fixed alphabets. The [fitting argument](../Rati/Condensation/FittingKernel.lean) uses the identity $\chi^2(QK\Vert PK)=\chi^2(Q\Vert P)$ for **joint** laws retaining the input.

The file preserves the histogram and the statistical experiment about the law. A simulator sees the file and a uniformly marked position and recovers the target channel on that state. The [scope of these guarantees](CONDENSATION_DESIGN.md#what-the-users-get) includes hidden refinements. The simulator may randomize.

## When does one file work for every weighting?

For each output $d$, draw an edge between $x_0(z)$ and $x_1(z)$ whenever $K(d\mid z)>0$. Merge duplicate edges. **Every edge must have at least one endpoint of degree one.** Equivalently, every connected component with edges is a star.

In a star, both readers can identify a common centre and one report is fixed given that centre. This gives [conditional independence for every choice of probabilities](../Rati/Condensation/StarForest.lean). If an edge has neighbours at both ends, put equal probability on the three states giving those edges. At that output, conditional independence on the common component would require the missing fourth edge. [Three states therefore witness positive regret](../Rati/Condensation/RegretStars.lean), even if the original alphabet also contained the fourth edge.

[`all_weights_exact_iff`](../Rati/Condensation/AllWeights.lean) proves that this test is necessary and sufficient for one table per length to meet **every** weighting at **every** law within the usual [logarithmic fee](CONDENSATION_WEIGHTS.md#what-the-universal-file-pays). A particular law can have zero regret even if the test fails.

At any $t\ge0$, [`all_weights_iff`](../Rati/Condensation/AllWeights.lean) gives the general criterion. The three separate minima must be jointly feasible at every law. If this fails, [one fixed law forces linear regret](../Rati/Condensation/RegretGap.lean) for every length, even throughout a small interval of larger tolerances. The graph characterization and the formula $r(Y)$ above are proved for **exact** simulation only.

The [worked examples](../examples/Condensation.lean) are in `Decisions`, section `Regret`.
