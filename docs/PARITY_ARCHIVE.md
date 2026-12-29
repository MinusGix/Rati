# A thousand pairs, ten bits and every noise experiment

Two labs observe 1,000 independent pairs of fair bits. The bits in a pair disagree with probability $0<p<1/2$, unknown to everyone. A third scientist wants data for a test of the noise, and can choose the test years later. Give that scientist a single number,

$$
K=\#\{i:X_i\ne Y_i\}.
$$

There are 1,001 possible answers. **Ten bits suffice, and nine cannot suffice**, even if the archive and the scientist can both use randomness and the only two candidates are $p=1/8$ and $p=1/4$.

The guarantee is exact equality of distributions. The scientist can simulate the whole experiment, including private measurements of known laws. They cannot use the simulation to tell which of the original pairs disagreed. The number of disagreements in the simulated data must agree with the one in the original sample. All those statements concern a fixed block size.

## How to read the archive

1. Select $K$ positions uniformly without replacement. These will be the disagreements.
2. Toss an independent fair coin for each left bit. Copy it to the right except at the selected positions.
3. If the observations have independent private masks, draw each afresh from its specified law.

No step uses $p$. Within a level of the count, all disagreement patterns have the same probability $p^K(1-p)^{n-K}$. The [uniform shuffle](../Rati/Learning/CountShuffle.lean) reproduces their joint law. The [conditional channel](../Rati/Condensation/ParityArchive.lean) then supplies the other readings. This is a finite instance of statistical sufficiency.

A different question is how to preserve an actual position, perhaps to decide whether to check its wiring. When $0<K<n$ there is more than one possible set of original positions. The count loses this distinction.

## What two noise settings tell us

For any fixed channel from a binary word to a public label, allow a randomized decoder back to a word. Suppose their composition $T$ preserves two laws $P,Q$ on words, with $P$ positive everywhere. For $r=Q/P$,

$$
\sum_{w,v}P(w)T(v\mid w)\big(r(w)-r(v)\big)^2=0.
$$

Expand the square. The two square terms have expectation $\mathbb E_P r^2$ by stationarity of $P$. The product has expectation $\mathbb E_Q r$ by stationarity of $Q$. These numbers agree. Thus [every possible transition preserves the likelihood ratio](../Rati/Learning/StationaryRatio.lean). In particular any two words that can emit the same label have the same ratio.

For two interior biases $p<q$ the ratio is

$$
\left(\frac{1-q}{1-p}\right)^n
\left(\frac{q(1-p)}{p(1-q)}\right)^K .
$$

It [strictly increases with $K$](../Rati/Learning/CountLikelihood.lean). Therefore the count can be read from the label, and the same decoder already works for every bias. All $n+1$ counts occur. This proves the [minimum alphabet size](../Rati/Learning/CountArchive.lean), including for randomized encoders.

For a fixed function $S$ of both masked readings across a whole block, the [following tests are equivalent](../Rati/Condensation/ParityArchiveTests.lean).

* A single decoder can restore the distribution of the disagreement word at two specified distinct noises.
* The actual count $K$ is a function of $S$.
* At every noise one decoder can simulate the full pair of masked words, with the same decoder for all noises.

## Adding the guarantee to a record already in use

Append $K$ to $S$. Every other sufficient refinement must determine $(K,S)$. The **smallest increase in shared entropy** is therefore exactly $H(K\mid S)$. The [two-reader storage objective](../Rati/Condensation/ParityArchiveCost.lean) obeys

$$
V(K,S)\le V(S)+H(K\mid S)\le V(S)+\log(n+1).
$$

Here $V$ is the largest entropy excess, minimized over lossless private records for that shared record. The extra public entropy is an upper bound on the increase of $V$. These are different prices. Keeping the original reports as private files always works.

This explains the large difference from [saving one label per pair](PARITY_DISAGREEMENTS.md). If each pair is encoded separately at the one-pair minimum, simulating $n$ fresh disagreement bits to uniformly vanishing error needs more than every fixed multiple of $n^2$ records. A joint encoder sees all the raw pairs before discarding anything. Its count uses $n$ pairs and has zero simulation error. Adding a count **after** throwing the raw pairs away generally fails.

See [the examples](../examples/Condensation.lean) and [What must a concept preserve?](CONDENSATION_SYNTHESIS.md).

```sh
lake build Rati.Learning.CountArchive Rati.Condensation.ParityArchiveCost
lake build examples.Condensation examples.CondensationAudit
```
