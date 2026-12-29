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

This explains the large difference from [saving one label per pair](PARITY_DISAGREEMENTS.md). If we choose any one-pair optimum at a design noise and use it unchanged on each later pair, simulating $n$ fresh disagreement bits to vanishing joint error uniformly in the new noise needs more than every fixed multiple of $n^2$ records. A joint encoder sees all the raw pairs before discarding anything. Its count uses $n$ pairs and has zero simulation error. Adding a count **after** throwing the raw pairs away generally fails.

## One table for every noise

The count answers a question about the population. What if the scientist also wants to predict the readings **at their original positions**? Save a forecast word $Z$ alongside $K$. The ten bits in the example buy the count alone. The forecast has its own cost.

[One deterministic table at each length](../Rati/Condensation/ParityArchiveRate.lean) gives all of the following guarantees at once. Fix the table **before** choosing the noise, the finite private mask alphabets or the laws of the independent masks. Use it on the bits alone.

* Both labs recover all their own observations, including masks, with the help of their private files.
* The scientist can simulate the complete experiment for any decision about $p$. The simulator needs the mask laws if the simulated sample should include masks.
* On **every input**, each lab's bit word differs from $Z$ in at most $K$ positions. This gives mean error at most $p$ per bit on either word.
* Write $V$ for the total two-reader excess in nats at this table. For every $n\ge1$ and $0<p<1/2$, with $h$ binary entropy in nats,

$$
\begin{aligned}
R(p)&=h(p)-(1-p)h\!\left(\frac{p}{2(1-p)}\right)-p\log 2,\\
nR(p)&\le V\le nR(p)+5+\tfrac12\log 2+\tfrac92\log(n+1).
\end{aligned}
$$

The [lower bound](CONDENSATION_BLOCKS.md) applies even to a designer who knows the noise and may randomize. The per-pair gap goes to zero [uniformly](../Rati/Condensation/ParityArchiveLimit.lean), even for noises and mask laws changing with the block length. A fixed positive length still has a [strict gap](CONDENSATION_LENGTH.md).

For **1,000 pairs**, Lean proves $V<102$ nats at every noise. Repeating the best one-pair rule at the [crossing](PARITY_PEAK.md) costs more than 218 nats. The comparison concerns the largest of three entropy excesses. It says neither that the entire archive occupies 102 nats nor that this table matches the gate's $p/2$ prediction error. The [price of greater accuracy](CONDENSATION_PREDICTION.md) is a separate constraint.

### How can the table work without a noise estimate?

Two input pairs of words with the same count $k$ have exactly the same probability $2^{-n}p^k(1-p)^{n-k}$. Build a table separately on each such set. Inside it there is just one distribution to design for, the uniform one. Changing the noise changes how often the sets occur.

Start from the left word. Flip $\lfloor k/2\rfloor$ disagreements and $\lfloor\min(k,n-k)/2\rfloor$ agreements. For instance, if two of eight positions disagree, flip one of those two and one of the six others. There are twelve possible forecasts, each two mistakes away from either word. In general the [number of choices](../Rati/Condensation/ParityArchiveTable.lean) is

$$
\binom{k}{\lfloor k/2\rfloor}
\binom{n-k}{\lfloor\min(k,n-k)/2\rfloor}.
$$

Why introduce mistakes on agreements? It lets many inputs use the same public word. The [covering lemma](../Rati/Condensation/LayerCover.lean) selects one of the choices at each input, favoring reuse within each set. The entropy bound depends on the chance a uniformly drawn word is acceptable, the count above divided by $2^n$. [Rounding and covering](../Rati/Condensation/ParityArchiveCover.lean) cost logarithmically many nats.

The delicate case is very small $p$. A [bound on the negative log of that chance](../Rati/Condensation/ParityArchiveAllowance.lean) has a linear term in $K-np$ and a quadratic term $4(K-np)^2/(np)$. The linear term [averages to zero](../Rati/Condensation/ParityArchiveMean.lean). The quadratic one costs just $4(1-p)$ in expectation, even when $np$ is tiny. This is where uniformity comes from.

The proof establishes existence by a finite search that can be very large. Efficient encoding and the best small tables with an accuracy constraint remain practical questions.

See [the examples](../examples/Condensation.lean) and [What must a concept preserve?](CONDENSATION_SYNTHESIS.md).

```sh
lake build Rati.Learning.CountArchive Rati.Condensation.ParityArchiveCost
lake build Rati.Condensation.ParityArchiveLimit
lake build examples.Condensation examples.CondensationAudit
```
