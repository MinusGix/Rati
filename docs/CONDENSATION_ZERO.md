# When is the price exactly zero?

Both readers see the same bit. The observer asks for the bit and a second bit of the same bias. On every inspected tuple the two tracks should look like independent iid samples. The observer also sees the entire public message, which must be simulable from the requested labels as an experiment about the inspected states.

For a word of length $n\ge 2$ the following cases are proved in Lean.

* **One position.** Every bias works for free. Use another position for the second bit. A cyclic shift suffices.
* **A fair bit.** One deterministic map of the word works for every tuple through $\lfloor n/6\rfloor$ positions at zero cost. The fraction is a sufficient bound.
* **Any rational nonuniform bit.** Already two positions are impossible at zero cost. For bias $b/(a+b)$ in lowest terms, choose the name of the bit so that $b>1$. For every $2\le k\le\delta n$ and all sufficiently large $n$, every exact code costs at least
  $1/(2(a+b)^n)$ nats in total, and some exact code costs at most $A e^{-cn}$. Here $\delta,c,A>0$ depend only on the bias. Both bounds hold for arbitrary independent finite private masks at each length. The exponential rates need not match.
* **Transcendental and algebraic biases.** [The exact bit test](CONDENSATION_BITS.md) excludes all transcendental biases. At $p=1/\sqrt 2$ [pairs work on 49 positions](CONDENSATION_COPY.md) and [a positive fraction works on long words](CONDENSATION_RATE.md). At $p=2^{-1/3}$ fair tags work at a positive fraction, yet pairs with the original bias fail.
* **Changing the requested bias.** At $p=2^{-1/3}$, a tag of bias $3p-2$ [works for pairs and fails for triples](CONDENSATION_ROWS.md). The same source gives [every finite positive cutoff](CONDENSATION_ORDERS.md). For all finite labels on any shared bit, unbounded orders imply [a positive fraction](CONDENSATION_CONSENSUS.md).
* **The entire word.** Without private masks the price is $nH(J)$ for every bias, where $J$ denotes the shared bit.

See [the checked examples](../examples/Condensation.lean), [`Supplies.one` and `biased_copy_iff`](../Rati/Condensation/TagCopy.lean), [`fair_copy`](../Rati/Condensation/TagUniform.lean), [`biased_copy_price`](../Rati/Condensation/OneGap.lean) and [`full_tag`](../Rati/Condensation/SharedTags.lean). The difference between zero and exponentially small concerns the **price**. Every inspected law is exact throughout.

## The common word is the only source of free randomness

Suppose each reader can compute $J$ and $H(J)=I(X;Y)$. This includes the [common part of any perfect source](CONDENSATION_CUTOFF.md). For a requested observation $T$ that is equivalent to $J$ in every decision problem, literal zero cost has a finite combinatorial test. There must be a deterministic map $d$ of the shared word such that

$$
(J_i,d_i(J^n))_{i\in A}\ \sim\ (J,T)^{\otimes |A|}
\qquad\text{for every } A\subseteq [n],\quad |A|\le k.
$$

In one direction, [the entropy bounds](CONDENSATION_LABELS.md#why-both-directions-of-simulation-matter) force the public message and $J^n$ to determine one another at zero cost. In the other direction, publish $J^n$ and use $d$ as decoder. Decision equivalence supplies precisely the posteriors needed to simulate this message. See [`labelMap_iff`](../Rati/Condensation/LabelMap.lean). Even without assuming decision equivalence, one free nonempty inspection [forces direct price zero](../Rati/Condensation/SharedZero.lean) and hence that equivalence.

The criterion holds for every refinement in which both readers retain their reports and their mutual information does not increase, including independent private masks. The map is required to work for **all** the tuples. It may mix coordinates across the entire word.

## Uniform common part

Let $J$ be uniform on $q$ values. The following are equivalent for any fixed finite channel producing $T$.

1. Some positive length permits one free inspection.
2. There is an integer $L>0$ such that every $k\ge 1$ and $n\ge Lk$ permit inspection through order $k$ for free.
3. The [direct price](CONDENSATION_LABELS.md#a-complete-test-at-the-limiting-price) is zero and the probabilities $\Pr(T=t)$ are integer multiples of $q^{-(m+1)}$ for some common integer $m\ge 0$.

See [`uniform_one_iff`, `uniform_free_iff` and `masked_free_iff`](../Rati/Condensation/UniformZero.lean). The first test counts preimages among $q^n$ words. Conversely, $T$ reveals $J$, so each positive label occurs in just one row. Multiplying its marginal probability by $q$ gives the conditional probability in that row. Thus [a uniform word of length $m$ suffices to sample each row](../Rati/Condensation/UniformLabels.lean). This also handles unused labels.

A sufficient finite condition for the deterministic construction, for $k\le n$, is

$$
\binom nk (q^m)^k < 2^{n-k}.
$$

[An elementary binomial estimate](../Rati/Condensation/TagSize.lean) gives a suitable $L$ for each $q^m$. In particular $L=6$ works for $q=2$, $m=1$.

### Why the construction works for composite alphabet sizes

Name the letters by residues modulo $q$, and take $G=(\mathbb Z/q\mathbb Z)^m$. For a table of coefficients $a_{ji}\in G$, use $\sum_j J_j a_{ji}$ as the extra randomness at position $i$. For each set $A$ of $k$ positions we want the rows outside $A$, restricted to columns in $A$, to span $G^A$. Then the inputs on $A$ can be prescribed first, and the remaining rows can correct the output to any desired value. A [surjective additive map](../Rati/Condensation/UniformImage.lean) takes a uniform input to a uniform output.

Choose the table uniformly. Given the table, let $p$ be the distribution of the sum of a uniform random subset of the outside rows restricted to $A$. If

$$
|G|^k \sum_v p(v)^2-1 < 1,
$$

every element of $G^A$ is a difference of two subset sums. Otherwise $p$ and one of its translates have disjoint supports, contradicting Cauchy–Schwarz applied to their sum. For two distinct subsets the difference is uniform over the choice of table, by translating one row in their symmetric difference. The expected left hand side is at most $|G|^k/2^{n-k}$. Summing over $A$ proves that one table works for every choice of positions. See [DifferenceCover](../Rati/Condensation/DifferenceCover.lean), [SubsetSums](../Rati/Condensation/SubsetSums.lean) and [LinearTags](../Rati/Condensation/LinearTags.lean). This is an existence proof. It does not establish an efficient table search or the largest possible fraction.

## A length-independent obstruction

Suppose the common letters have probabilities $W_x/N$ with integer weights. Suppose some $b>1$ divides every weight except $W_a$, and $\gcd(b,W_a)=1$. This includes every rational nonuniform bit. Then either the observation already has a free one-letter code and works on **every whole word**, or the inspection order at zero cost is bounded independently of length. [`bounded_zero`](../Rati/Condensation/BiasedZero.lean) gives one ceiling for all the allowed refinements.

For the key step take any row $J=x$ and any label with conditional probability $s/q$, $0<s<q$. If the deterministic map works through order $k$, then

$$
b^k\mid s \quad\text{or}\quad b^k\mid(q-s).
$$

In particular $b^k<q$. There is no rationality assumption on the requested channel. If one free inspection is ever possible, [counting words](../Rati/Condensation/RowBound.lean) already makes all these probabilities rational.

To see the divisibility, fix the input at the chosen position to $x$ and score the output there by $q$ times the indicator of the label minus $s$. This [integer score](../Rati/Condensation/RowDivisibility.lean) has mean zero against every test of fewer than $k$ input letters. Expand the indicator of the all-$a$ word as

$$
\prod_i (1-\mathbf 1_{J_i\ne a}).
$$

Multiply by the score and sum with the integer word weights. Terms of degree below $k$ vanish. Every remaining term has at least $k$ weights divisible by $b$. On the all-$a$ word itself the weight $W_a^n$ can be cancelled modulo $b^k$. This gives the claim. See [`score_divides`](../Rati/Condensation/ScoreDivisibility.lean). For copying a biased bit take $s=b$ and $q-s$ coprime to $b$. The test forces $k\le 1$.

## Turning impossibility into a price bound

If the total price is $V$, [a deterministic decoder](../Rati/Condensation/Translation.lean) guesses the entire message from the common word with error at most $1-e^{-2V}\le 2V$. Using the guessed message changes the probability of any given tuple outcome by at most $2V$. If the target and deterministic probabilities are both multiples of $1/L$, then $2V<1/L$ forces them all to agree. [`zero_or_gap`](../Rati/Condensation/LabelRounding.lean) thus gives either a free code or a lower bound of $1/(2L)$.

For example, if a free single inspection works at length $m$ and the common law has denominator $N$, take $L=N^{\max(n,mk)}$. The denominator of the target pair $(J,T)$ divides $N^m$ by that single inspection. For copying, $m=2$ suffices. This explains the lower bound at the top of the page. The [exponential upper bound](CONDENSATION_LABELS.md) has a different source. It follows from decision equivalence and positive shared entropy.

The [full rational classification](CONDENSATION_RATIONAL.md) covers every rational common law. A finite test on the component weights and channel entries decides whether unbounded orders are free. The test also distinguishes positive exponentially small cost from a positive gap per letter at a fixed fraction.
