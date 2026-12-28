# How much randomness must be prepared in advance?

Choose **one finite law** before learning the flip probability $p$. Give the two readers independent draws from it, independent also of the bits. After learning $p$, choose any decodable records. The law can depend on the desired accuracy. How small a fixed entropy budget permits arbitrarily small price error at **every** noise?

[Lean proves the minimum](../Rati/Condensation/ParityCommonBudget.lean). In bits per reader it is

$$
\boxed{h_2(r_\star)+2r_\star = 0.8971251706611047\ldots}
$$

Here $h_2$ is binary entropy in bits. The larger mark $r_\star\simeq0.147185985744097$ is measured at the [unique peak of the price](PARITY_PEAK.md). The [rational certificate](../Rati/Condensation/ParityCommonPrecision.lean) places the answer strictly between $0.89712517066110472$ and $0.89712517066110474$.

* For **every positive error** a finite implementation uses strictly less entropy than the displayed limit. The [integer search](PARITY_SEARCH.md) gives one implementation at rational noise.
* Fix **any smaller cap**. A finite set of rational noise levels above the crossing forces a positive price gap at one of them, uniformly over all common laws under the cap. This includes all sizes of alphabets, all decodable records and arbitrary finite hidden randomization.
* This measures the Shannon entropy of each draw. Exact generation from a fixed number of fair bits is a [different resource](PARITY_RATIONAL.md). A single fixed finite law cannot drive the error to zero.

## Why the peak governs the entire interval

Write $V(p)$ for the [unrestricted minimum](PARITY_SOLUTION.md) and $V_{\mu,\nu}(p)$ for the minimum when the two private laws are fixed. Costs and price errors below are in **nats**. For a law $\mu$ write $E(\mu)$ for its set of subset sums, including zero. An event test can realize a Bernoulli variable of bias $x$ precisely when $x\in E(\mu)$.

Above the [transition](PARITY_PINNING.md), an exact optimum requires the two pinned probabilities $q(p),r(p)$ as events, in either reader order. There is an [approximate converse](../Rati/Condensation/ParityEventStability.lean) too. At any **fixed** $p>p_\star$ and precision $\delta>0$ there is a price tolerance $\eta>0$ such that

$$
V_{\mu,\nu}(p)<V(p)+\eta
\quad\Longrightarrow\quad
\operatorname{dist}(q(p),E(\mu))<\delta,\quad
\operatorname{dist}(r(p),E(\nu))<\delta
$$

or the same statement with the laws exchanged. The tolerance is independent of both alphabets. The theorem constrains the available event probabilities. It leaves open how close the actual shared messages of a cheap code have to be to an exact priority partition.

The [reverse direction](../Rati/Condensation/ParityEventLimit.lean) is uniform in $p$. Approximate the two marks, then use the cheaper of the resulting priority record and the gate. Even the marks at a nearby noise suffice. Thus above the crossing, for a sequence of pairs of laws of varying sizes, price convergence at a fixed noise is **equivalent** to convergence of the event test, allowing a change of order at each step. At and below the crossing the gate already gives the unrestricted minimum with every pair of laws.

### A compactness argument with no alphabet bound

1. [Keep the large atoms](../Rati/Condensation/ParityKeepAtoms.lean). Protect any $k$ named outcomes in one reader's law. Preserve their masses and compress that law to at most $k+3$ outcomes without increasing the minimum price. The three extra constraints come from the two conditional costs and the joint bound.
2. [Restore small events](../Rati/Condensation/ParityRestoreEvents.lean). Protect every atom of size at least $d$. When transferring a subset of the new law back to the original, take the same large atoms and pack small ones up to the remaining amount. The shortfall is less than $d$.
3. [Apply this twice](../Rati/Condensation/ParityEventReduction.lean). Each alphabet now fits inside $\lfloor1/d\rfloor+3$ places. After padding by zeros the price is continuous on a compact product of simplices. Missing an event to prescribed precision in both orders is a closed condition. The [exact classification](PARITY_EQUALITY.md) rules out equality there. Use $d=\delta/2$ to pay for restoration.

### Finite tests suffice even with different laws

Choose a dense set of probes above the crossing, for example all rational noises in that interval. For each desired uniform error $\varepsilon>0$, [`Samples.finite_tests`](../Rati/Condensation/ParityFiniteTests.lean) provides a finite subset and a common $\eta>0$. If the same two laws come within $\eta$ of $V$ at every probe in that subset, they come within $\varepsilon$ at **all** real noises. The proof uses compactness to obtain the price tolerances. It gives no numerical schedule for them.

Consequently **pointwise convergence on those rationals implies uniform convergence on the whole interval**. Both laws may vary along the sequence. At each step the laws are chosen independently of the noise.

## Checking a common law by sorting

The [larger pinned probability](../Rati/Condensation/ParityPinCurve.lean) visits every value in $(0,r_\star)$, and [neither mark ever exceeds](../Rati/Condensation/ParitySearchRise.lean) $r_\star$. For independent copies of the same law the order disappears. It suffices to study a single interval of event sizes.

Say a law covers $[0,t]$ within $\delta$ from below if each $x$ there has an event of mass $y$ with $0\le x-y\le\delta$. With $t=r_\star$, [`Window.loss`](../Rati/Condensation/ParityMaskWindow.lean) gives

$$
0\le V_{\mu,\mu}(p)-V(p)\le 0.6\delta
$$

at **every** noise. Conversely, for every $\delta>0$ sufficiently small uniform price error forces this coverage, even at the two endpoints. Along a sequence the two errors vanish together.

There is a [test using only the atoms](../Rati/Condensation/ParityWindowGaps.lean). For $0\le t\le 1$ and $\delta\ge0$ the coverage condition is equivalent to

$$
\boxed{\qquad \min(a,t)\le\delta+\sum_{b<a} b\quad\text{for every atom of mass }a .\qquad}
$$

Count each strictly smaller atom once. Within a group of equal masses use the same preceding sum. Necessity follows by asking for an event just below $\min(a,t)$. For sufficiency try the largest remaining atom. If it fits, take it and continue. If it does not fit, the smaller atoms either suffice or miss by at most $\delta$.

For example the five weights $(55,5,2,1,1)/64$ pass with $t=r_\star$ and $\delta=1/64$. For the idle atom the preceding sum is $9/64$. This also gives the [minimum possible entropy and size](../Rati/Condensation/ParityInitialOptimal.lean) for the **exact** grid $0,1/64,\ldots,9/64$. Requiring the entire grid and allowing a shortfall throughout a real interval are different optimization problems.

## The optimal weights at finite precision

For any $0<\delta<t\le1/2$, choose $k$ so $z=t/2^k$ satisfies $\delta<z\le2\delta$. The following law [simultaneously minimizes entropy and alphabet size](../Rati/Condensation/ParityWindowOptimal.lean) subject to the interval test.

$$
\boxed{1-t+\delta,\quad \frac t2,\quad\frac t4,\quad\ldots,\quad\frac t{2^k},\quad z-\delta.}
$$

There are $k$ full halvings, possibly none, and $k+2$ atoms in total. For instance at $t=1/8$ and $\delta=1/64$ the weights are $(57,4,2,1)/64$. They realize the first eight integer counts, from 0 through 7. At the endpoint $8/64$ the shortfall is exactly $1/64$.

The key [mass bound](../Rati/Condensation/ParityWindowTail.lean) says that after deleting **any** $j+1$ atoms, at least $t/2^j-\delta$ mass remains. To see the induction, ask for an event just below $t/2^j$. If it avoids the deleted atoms, it supplies the desired lower bound. Otherwise put back one deleted atom in the event. That costs at most $t/2^j$, so the previous bound suffices. At the first step use $1-t\ge t$.

The displayed weights saturate these bounds. [A general majorization lemma](../Rati/Condensation/LawMajorization.lean) turns bounds after arbitrary deletions into lower bounds for additive concave costs, including entropy. It also powers the [full grid proof](../Rati/Condensation/ParityGridEntropy.lean).

At $\delta=t/2^{k+1}$ the [entropy in nats](../Rati/Condensation/ParityWindowLimit.lean) is

$$
f(1-t+\delta)+G(t)-G(\delta),
\qquad f(x)=-x\log x,\quad G(x)=f(x)+2x\log 2 .
$$

As $\delta$ tends to zero this gives $h(t)+2t\log 2$. Taking $t=r_\star$ proves the budget converse. The finite optimizer is for **interval coverage**. The argument does not claim the least entropy for a specified nonzero **price** error.

## Related problems

**Minimum-entropy coupling.** Requesting many event probabilities from one law asks for a single random variable from which each of many Bernoulli variables is a deterministic function. Their joint dependence is free. [Cheuk Ting Li, Theorem 8 and Corollary 9](https://arxiv.org/pdf/2006.07955#page=5) use geometric splitting for general marginal families. [Lemma 12](https://arxiv.org/pdf/2006.07955#page=9) treats finite Bernoulli families. For the parity interval the required masses occupy a small part of the source, so geometric splitting is needed only on that part.

**Subsum sets.** The comparison of each term with the tail also appears in the interval criterion for subsums of a summable series. See [Nitecki's discussion of Kakeya and Hornich](https://arxiv.org/pdf/1106.3779#page=9). The finite test here allows an absolute shortfall and stops at a prescribed target.

## Reproduce

```sh
lake build Rati.Condensation.ParityCommonPrecision Rati.Condensation.ParityInitialOptimal
lake build examples.Condensation examples.CondensationAudit
```

The [worked examples](../examples/Condensation.lean) include the five-outcome grid lower bound, a direct shortfall test and the common entropy threshold. The main theorems live under `Rati.Condensation.NoisyParity.Masks.Stability`.
