# How many input letters buy exact local randomness?

Take a shared word of independent bits, each true with probability $p=1/\sqrt2$. Both readers must print the word and append another bit to each position. One deterministic map has to make every inspected tuple look like independent pairs of independent $p$-bits.

**A positive fraction of the positions works.** The earlier [six-input rule](CONDENSATION_COPY.md) gave a concrete pair test and a way to reach each fixed order. The [square-root construction](../Rati/Condensation/RadicalRate.lean) gives one constant $L$ such that every $n\ge Lr$ works for order $r\ge1$. The best fraction is open. Every limit of achievable fractions is [strictly below $0.220055728876719106$](../Rati/Condensation/SquareLimit.lean).

## The classification

Take **any shared bit**, including a bias with no rational power. The requested channel can have arbitrary real entries and any finite label alphabet. Under the [common-part hypotheses](CONDENSATION_ROWS.md#a-common-reduction-for-all-finite-channels),

$$
\text{arbitrarily high free orders}
\quad\Longleftrightarrow\quad
\text{a fixed positive fraction is free}.
$$

[`bit_fraction_iff`](../Rati/Condensation/BitFraction.lean) turns the [arithmetic test for unbounded orders](CONDENSATION_ORDERS.md) into a rate test. The forward implication starts with successes at any positive lengths, possibly very sparse. The conclusion holds at **every** $n\ge Lr$. In both statements the price is literally zero.

The [general proof](CONDENSATION_CONSENSUS.md) works even if **no** finite word yields a fair bit. In particular, for self-copying the test is simply [one successful pair](../Rati/Condensation/BitFraction.lean). The quartic $1+13X-90X^2+150X^3-75X^4$ has a root in $(0.328,0.329)$ that supports a positive fraction of copies, yet every finite event of rational probability has probability zero or one.

When $p^d=1/2$ and $d=b\,2^a$ with $b$ odd, the test is direct price zero and

$$
K(e,y)\in\mathbb Z[p^b]\qquad\text{for every state and every label}.
$$

* For $d=2$, one can copy the source bias itself.
* For $d=3$, only dyadic entries survive all orders. [Every finite positive cutoff](CONDENSATION_ORDERS.md) also occurs as one varies the tag.
* For $d=6$, the source cannot copy itself even on a pair. It can supply a second track of bias $p^3=1/\sqrt2$ through a positive fraction. Three true inputs give one draw of this intermediate bit.

The source can be more general for the upper bound. [`radical_sampling`](../Rati/Condensation/RadicalSampling.lean) needs only a fixed block of the finite common law that draws a bit of bias $u$ with $u^{2^a}=1/2$. It then handles all channels over $\mathbb Z[u]$ with direct price zero.

## The cost in source letters

Let $X$ have $m$ independent letters of law $\sigma$. Ask for $n$ output letters $Y=f(X)$ with a prescribed nonconstant law $\kappa$. There are two budgets in [`SeparateTuples`](../Rati/Condensation/SeparateTuples.lean). Inspect **any** $r$ input positions and **any** $r$ output positions, with no requirement that they match. The selected outputs must be independent draws of $\kappa$ and independent of the selected inputs.

For any repeatable nonconstant finite tag on any bit, [`sharp_bit_seed_length`](../Rati/Condensation/BitSeedLength.lean) bounds the minimum $m$, uniformly for $2\le r\le n$, by

$$
c\,r\log(en/r)\ \le\ m_{\min}(n,r)\ \le\ A\,r\log(en/r).
$$

The constants depend only on the two laws and logs are natural. The **lower bound** even holds when nobody sees any input letters. It applies to any finite source law. The **upper bound** passes the two separate inspections. [`bit_short_iff`](../Rati/Condensation/BitSeedLength.lean) shows that admitting such short seeds is itself equivalent to unbounded free orders. For $p^d=1/2$, [`half_short_iff`](../Rati/Condensation/SeedLength.lean) simply asks whether every tag probability belongs to $\mathbb Z[p^b]$.

The lower bound starts at two because repetition can supply identical one-position marginals. The length $m$ can exceed $n$ in this separate sampling problem. To use the actual shared word as the seed, take $r/n$ small enough that $A(r/n)(1-\log(r/n))\le1$, pad with unused inputs and inspect matching positions. This [single step](../Rati/Condensation/ShortSeeds.lean) yields the positive fraction.

## Why an irrational probability can be exact

Here is the simpler [proof for biases with a rational power](../Rati/Condensation/RadicalRate.lean). The [general construction](CONDENSATION_CONSENSUS.md#the-role-of-the-other-roots) replaces the square-root step by interpolation at all conjugates.

A fixed finite table of fair bits can only return dyadic probabilities. Instead, use two disjoint pieces of the original word. The first selects a table. The second supplies an isolated uniform index into that table. Some tables are biased a tiny amount above the target and some below. Their means are exact even after fixing the inspected inputs.

### A family of tables

For a binary output, the chance that all positions in $S$ are true should be $u^{|S|}$ for every $|S|\le r$. These probabilities [determine every small marginal](../Rati/Condensation/MomentBasis.lean) by inclusion and exclusion. The empty set enforces normalization.

1. Choose a [precision budget](../Rati/Condensation/ShortBudget.lean) $t=O(r\log(en/r))$. Both the number of these subsets and the concentration bound for degree-$r$ tests are at most $2^t$.
2. [Reserve mass](../Rati/Condensation/MomentReserve.lean) $2^{-2t}$ on each word whose true positions form one of these small subsets. A separating linear score would have to concentrate too much on the reserved words. Hence the remaining moments still admit a positive representation. A sparse representation needs at most $2^t+1$ further words.
3. Round the remaining masses down to multiples of $2^{-B}$, with $B\ge6t$. For any proposed moments on this grid within $2^{-6t}$ of the targets, let $\delta_S$ be the desired moment minus the current one. On the reserved word with support $T$, add
   $$\sum_{S\supseteq T,\ |S|\le r}(-1)^{|S|-|T|}\delta_S.$$
   This [inverts the moment equations](../Rati/Condensation/BitMonomials.lean) using integers alone. The [reserve covers the entire correction](../Rati/Condensation/MomentRounding.lean). The resulting masses are nonnegative and sum to one.

Thus a [deterministic table](../Rati/Condensation/MomentSampler.lean) exists for every such vector of grid moments. It remains to select the vector.

### Exact means on every small set of inputs

[`PowerGrid`](../Rati/Condensation/PowerGrid.lean) asks for simultaneous estimates of $u^j$ for $j\le T$, with pointwise error at most $2^{-T}$, denominator $2^{O(T)}$ and only $O(T)$ input letters. Each estimate must have exact mean $u^j$ even after fixing any $T$ inputs. We use $T=6t$ above.

The base $u=1/2$ is immediate. For one square-root step write $u^{d+1}=1/2$ with $d$ odd, $c=u^d$ and $M=24T$. On bits $x_i\in\{0,1\}$ put

$$
\ell_\pm(x_i)=\tfrac12\pm c x_i,\qquad
H_c(x)=\sum_{|S|\le T}\prod_{i\in S}\ell_-(x_i)\prod_{i\notin S}\ell_+(x_i).
$$

The two factors have means one and zero respectively for $+$ and $-$. Summing over every subset gives one pointwise. Each omitted term has a zero-mean factor outside any $T$ fixed positions. The same holds for each retained term after swapping signs. So $H_c$ has conditional mean one and $H_{-c}$ has conditional mean zero. The [pointwise bounds](../Rati/Condensation/FilterBounds.lean) are very different,

$$
|H_c|\le 2^{2M},\qquad |H_{-c}|\le 8^T(3/4)^M\le 2^{-5T}.
$$

Round $u^j$ down to a multiple $a$ of $2^{-53T}$. Now use

$$
a+(u^j-a)H_c+\big((-u)^j-a\big)H_{-c}.
$$

The large factor multiplies a tiny rounding error. The other factor is uniformly tiny. The whole expression is unchanged under $u\mapsto -u$, so only **even powers** remain. Replace these by estimates for $u^2$ from a fresh block. The [coefficient bounds](../Rati/Condensation/FilterTrace.lean) and [precision calculation](../Rati/Condensation/FilterStep.lean) keep the error within budget and the length linear in $T$. Pairwise AND supplies the squared bias for the [induction](../Rati/Condensation/RadicalGrid.lean).

Finally a fixed block gives a fair bit. [`hidden_bits`](../Rati/Condensation/GridSeed.lean) supplies $B$ fair bits isolated from $r$ input positions using $O(B+r)$ more letters. [Combining the blocks](../Rati/Condensation/GridTuples.lean) gives exact laws after both inspections. Grouping a fixed number of bits per position gives any label that can be drawn from such a block.

## Why a shorter seed cannot suffice

For a word $y$ of $n$ letters with target law $\kappa$ define a weighted volume

$$
V_t(y)=\sum_{|S|\le t}\prod_{i\in S}\left(\frac1{\kappa(y_i)}-1\right).
$$

For each $S$ replace the factors by $\mathbf1_{\{Y_i=y_i\}}/\kappa(y_i)-1$ and sum to get a function $P_y(Y)$. Products on different subsets are orthogonal under the product law. Hence $P_y(y)=\mathbb E P_y(Y)^2=V_t(y)$. The square tests at most $2t$ positions per term, so its expectation is unchanged under any matching marginals of order $r\ge2t$. The contribution at $y$ alone gives

$$
\Pr(Y=y)\, V_t(y)\le 1.
$$

This is the [pointwise bound](../Rati/Condensation/WordAtom.lean). The all-true binary case is the classical moment bound of [Benjamini, Gurel-Gurevich and Peled, Theorem 23](https://arxiv.org/pdf/1201.3261#page=10). See also [Peled, Yadin and Yehudayoff](https://arxiv.org/pdf/0801.0059#page=4) for the extremal problem. Averaging the volume gives the [support bound](../Rati/Condensation/VolumeBound.lean) $\sum_{j=0}^t\binom nj(|D|-1)^j$ on an alphabet $D$, the even-strength form of [Rao's orthogonal array bound](https://arxiv.org/pdf/2608.07125#page=8). Here the alphabet probabilities and the weights on the support can both be unequal.

For a nonconstant law the factors are uniformly bounded below by some $b>0$. Comparing the first $t$ binomial coefficients at sizes $n$ and $t$ gives $V_t(y)\ge(1+bn/t)^t$. Take $t=\lfloor r/2\rfloor$. [Every possible word has surprise](../Rati/Condensation/WordSurprise.lean) at least a constant times $r\log(en/r)$. Averaging gives the entropy bound. A deterministic map cannot increase entropy.

### The all-true input

Apply the same test to the **joint** letter consisting of the true input and its tag. At $p=1/\sqrt2$ each joint letter has probability at most $1/2$. The all-true input has probability $2^{-n/2}$ and maps to a single word. Therefore [`square_volume`](../Rati/Condensation/TagVolume.lean) gives

$$
\left(\sum_{j=0}^{\lfloor r/2\rfloor}\binom nj\right)^2\le 2^n.
$$

In particular a pair requires at least six positions. Along any successful sequence with $n\to\infty$ and $r/n\to x$, the [binomial layer bound](../Rati/Condensation/TagEntropy.lean) gives $h(x/2)\le\log(2)/2$. The same half-bit equation determines the [unmasked switch in parallel parity](../Rati/Condensation/ParityParallelPivot.lean). [`square_limit`](../Rati/Condensation/SquareLimit.lean) reuses its certified bracket to bound $x$ by twice the switch point. This coincidence of equations gives a ceiling here. It does not establish achievability at the ceiling.

## Verified boundary

The results linked above are Lean theorems. [Worked examples](../examples/Condensation.lean) use the public import. The constants are independent of $n,r$ but can depend strongly on the fixed laws. Neither an efficient sampler nor the optimal leading constant is supplied. For a larger finite common alphabet, the [rational classification](CONDENSATION_RATIONAL.md) gives the equivalence for rational laws and channels. The arbitrary finite alphabet question remains open here.
