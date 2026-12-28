# How many positions can each channel supply for free?

A shared bit need not be able to copy itself. It may still supply other labels, even at a positive fraction of the positions. Here is an entire family of examples on **the same source**. Let the common bit have bias $p=\sqrt[3]{1/2}$. Show that bit at every inspected position, together with an extra bit of a prescribed bias.

| Extra bias | Largest free inspection order |
|---|---|
| $p$ | Exactly one for every $n\ge2$. |
| $3p-2$ | Exactly two at every sufficiently large $n$. No positive length allows three. |
| $\{3^{k-1}(k-1)!\,p\}$ | Exactly $k$ for every positive integer $k$, once the word is long enough. |
| $1/2$ | At least a fixed positive fraction of $n$ for all sufficiently large $n$. |

Braces denote fractional part. The first two rows are the first cases of [the cutoff formula](CONDENSATION_ORDERS.md). These are [exact tests](../Rati/Condensation/CubePair.lean) of **one** deterministic map per length and order on **every** tuple up to the requested order. The [independent tag](../Rati/Condensation/SharedTags.lean) includes the original bit. The whole message must also be simulable about the inspected states. See [the Lean examples](../examples/Condensation.lean) in `CondensationExamples.Words`.

There is a reason [one pair of genuine copies](CONDENSATION_COPY.md) suffices for every fixed order. Such copies can feed back into the very same rule. The second example has a different output bias and shows why one cannot drop that condition.

## A common reduction for all finite channels

Suppose both readers can compute $J$ from their reports, and $H(J)$ equals the mutual information of the reports. Write $\sigma$ for the law of $J$ on its positive support and $K$ for the requested finite channel. Include the [direct price test](CONDENSATION_ZERO.md) throughout. It must be zero. Equivalently, states with the same common letter have identical rows of $K$, and rows belonging to distinct common letters have disjoint supports. Thus a label recovers $J$ but may also contain random detail.

For any $k\ge1$ the following are [equivalent](../Rati/Condensation/RowOrder.lean).

* A positive word length works at literally zero cost through order $k$.
* The direct price is zero, and one can sample each row deterministically from a word of shared letters of a common length. Each row draw must retain its distribution when any $k-1$ or fewer of those letters are fixed.
* All sufficiently large lengths work at that order.

The [forward reduction](../Rati/Condensation/RowEvent.lean) fixes one inspected letter. For the reverse, place the input words on [intersecting lines](../Rati/Condensation/SpreadDraws.lean). A prescribed tuple fixes the row choices at all inspected positions. Each of the other positions can then expose at most one input to a given draw. The [product argument](../Rati/Condensation/JointDraws.lean) applies even to different rows.

In particular, `ExactCode.longer` extends a zero-cost code on $m>0$ letters through the same positive order to **all $n\ge4m^2$**. This statement needs no prior hypothesis about a common part. A successful code implies the requisite structure. The [refinement results](../Rati/Condensation/ZeroRefinement.lean) include arbitrary independent finite private masks.

For a [mixed finite law](CONDENSATION_SAMPLING.md#the-exact-test) and $k\ge2$, the [individual events suffice](../Rati/Condensation/ScalarRows.lean). For each $e,d$ ask separately for an event of probability $K(e,d)$ retaining its probability on revealing any $k-1$ letters. Their lengths may differ. Equivalently, each nonzero entry has a signed integer score with this conditional mean and stays positive under every nonnegative specialization of the source ring. For [unbounded orders](CONDENSATION_SAMPLING.md) these scores can be replaced by membership in a single number field.

## Arithmetic of an arbitrary shared bit

Let $p=\Pr[J=1]\in(0,1)$. A transcendental bias admits a [free pair](../Rati/Condensation/BitDegree.lean) only if a full single letter is already free. For algebraic $p$, let $Q$ be its primitive irreducible polynomial over the integers.

### The endpoint bound

Write $E(Q)=\max(|Q(0)|,|Q(1)|)$. At any positive free order $k$ a nontrivial row probability $q=K(e,d)\in(0,1)$ is algebraic. If its primitive irreducible polynomial is $R$, then

$$
\boxed{\quad E(Q)^k\le E(R).\quad}
$$

The isolated event has an integer probability polynomial $F$. Over the reals, $F(X)-q$ is divisible by $(X-p)^k$. Hence $R(F(X))$ is divisible by $Q(X)^k$ [over the integers](../Rati/Condensation/BitContact.lean). At either endpoint $F$ is zero or one, and neither endpoint is a root of $R$. This gives [`ExactCode.endpoint_bound`](../Rati/Condensation/BitEnds.lean).

Thus **any** repeatable channel beyond a free full letter requires both unit endpoints $|Q(0)|=|Q(1)|=1$. The derivative test from [copying the source itself](CONDENSATION_BITS.md) is a separate question.

### One or two positions

For the [general test](CONDENSATION_ORDERS.md#two-tests-for-a-general-channel), use higher derivatives at any fixed order or a single condition on conjugates for all orders at once. For a common bit, the latter also decides whether a [positive fraction](CONDENSATION_CONSENSUS.md) works. For every finite common source, [one number field](CONDENSATION_FRACTION.md) controls all channels with unbounded free orders. Even the absence of every nontrivial uniform draw is compatible with a positive fraction of copies.

Assume both endpoints are units. Apply the following tests independently to every row entry, in addition to the direct price test. Zero entries are allowed.

* **One position.** Each nonzero entry must be $H(p)$ for some $H\in\mathbb Z[X]$ with $H(t)>0$ at every root $0<t<1$ of $Q$.
* **Two positions.** Also require $H'(p)\in Q'(p)\mathbb Z[p]$. Equivalently, choose the representative with $H'(p)=0$. Subtracting $GQ$ changes the derivative by $G(p)Q'(p)$ and preserves the values at all conjugates.
* **All fixed orders if the bit copies itself.** The first test alone suffices. In this case $Q'(p)$ has an inverse in $\mathbb Z[p]$.

See [`bit_one_iff` and `passing_orders_iff`](../Rati/Condensation/BitRows.lean), [`flat_value_iff`](../Rati/Condensation/BitSlope.lean) and [`bit_pair_rows_iff`](../Rati/Condensation/BitPairRows.lean). When $p$ is the only interior root, the sign check at other roots disappears.

### Why separate entries can be tested together

The sign condition at conjugates is necessary because a nonempty event has positive probability at every interior bias. To prove sufficiency, begin with the chosen representatives $H_d$ and absorb the polynomial residual $1-\sum H_d$ in one nonzero label. This preserves the values at every conjugate. When all derivatives vanish at $p$, it preserves that too.

We can repair the signs away from the roots by mixing the representatives with a fallback probability partition $B$. Write $T=X(1-X)$ and choose $m$ so that

$$
L=1-Q^2(1-T)^m=T W,\qquad W>0 \text{ on }[0,1].
$$

The [window construction](../Rati/Condensation/BitWindow.lean) gives $0\le L\le 1$, with equality to one exactly at roots. Use $B_d=T(1-T)^s$ for the smaller nonzero branches, with $s$ large, and put the remainder on the distinguished label. Leave any zero labels at zero. For large $k$ use

$$
P_d=B_d+L^k(H_d-B_d).
$$

Then $\sum P_d=1$ and $P_d-H_d$ is divisible by $Q^2$. After removing endpoint factors, positivity follows by compactness, first near the roots and then on the remainder. The [interpolation theorem](../Rati/Condensation/BitLift.lean) and [integer layer counts](../Rati/Condensation/BitPartition.lean) realize the whole partition on one finite word. For pairs the [selection argument](../Rati/Condensation/BitRowDraw.lean) turns zero total derivative into independence from each input.

For comparison, the classical clopen value test of Yingst for one event also involves signs at the interior conjugates. See [Akin, Dougherty, Mauldin and Yingst, Theorem 6.6](https://math.unt.edu/~mauldin/papers/no142.pdf#page=47). The Lean development proves its finite partition statements directly.

## Rational labels at any bias

Let $g$ be the gcd of all **nonconstant** coefficients of $Q$. For $N>1$ a finite word gives an exactly uniform draw on $N$ labels [if and only if](../Rati/Condensation/BitUniform.lean) the bias is algebraic, both endpoints are units and $N$ divides some power of $g$.

The constant term is a unit, so $g$ has an inverse in $\mathbb Z[p]$. Conversely, if a prime is invertible there, reducing the Bézout identity modulo that prime makes $Q$ into a constant unit. Hence the prime must divide every higher coefficient. See [`base_power_iff`](../Rati/Condensation/BitBase.lean) and [`value_rat_iff`](../Rati/Condensation/BitRationalValue.lean).

For an arbitrary shared bit and a **rational channel**, [`rational_bit_orders_iff` and `rational_bit_fraction_iff`](../Rati/Condensation/BitRationalRows.lean) give the complete test.

* If one whole letter is free, all orders are free.
* Otherwise, require the direct price to vanish, the bias to be algebraic with unit endpoints, and every reduced denominator to divide a power of $g$.
* Whenever unbounded orders work, so does a **positive fraction**. Extract a uniform draw and use the [finite alphabet construction](../Rati/Condensation/RationalSupply.lean).

The rationality requirement here is on the **requested probabilities**. [The general ring test](../Rati/Condensation/FiniteRationalRows.lean) allows an arbitrary finite common alphabet. The [finite rational source theorem](CONDENSATION_RATIONAL.md) instead allows arbitrary requested probabilities on a rational source.

## All labels when a power of the bias is rational

The clearest case is $p^d=1/2$. Write $d=b\,2^a$ with $b$ odd. By [`half_rows_iff`](../Rati/Condensation/RadicalRows.lean) and [`half_fraction_iff`](../Rati/Condensation/RadicalRate.lean), the exact criterion for a positive fraction is the same as for arbitrarily high free orders,

$$
\boxed{\quad \text{direct price}=0,\qquad K(e,y)\in\mathbb Z[p^b]\text{ for every entry}.\quad}
$$

* For the cube root, exactly the dyadic probabilities survive. For **every odd** $d$, unbounded orders again imply [a positive fraction](../Rati/Condensation/RadicalDyadic.lean).
* For the sixth root the surviving ring is $\mathbb Z[1/\sqrt2]$. It includes irrational probabilities even though copying the original bias fails.
* For the fourth root the entire value ring survives. The bit can copy itself.

For the construction, take the AND of $b$ inputs. It has bias $p^b$ and can copy itself because its degree is a power of two. Its polynomial has a unique positive root. Sample all rows using the [positive value criterion](../Rati/Condensation/BitValues.lean), then [repeat them through this intermediate law](../Rati/Condensation/RowSampling.lean).

For **any** $p^d=q\in\mathbb Q$, with $d>0$, [`rational_power_rows_iff`](../Rati/Condensation/RationalPowerRows.lean) first allows the full-letter case. Otherwise it requires direct price zero and integers $a\ge0$, odd $b>0$ and $s>0$ such that $d=b\,2^a s$, $q=2^{-s}$ and the entries lie in $\mathbb Z[p^b]$. This covers representations with redundant exponents. [`rational_power_fraction_iff`](../Rati/Condensation/RadicalRate.lean) promotes every such success to a fixed positive inspection fraction, even for irrational labels.

### Why the odd part appears

Fix $p^d=1/2$ and a label probability $q=P(p)$. Group the monomials of $P$ by degree modulo $d$ to write

$$
q=\sum_{r=0}^{d-1} p^r c_r,\qquad c_r\in\mathbb Z[1/2].
$$

The [coefficients](../Rati/Condensation/BitSections.lean) are independent of the representative. At order $k+1$ there is another representative $F$ with $F(X)-q$ divisible by $(X-p)^{k+1}$ over the reals. Apply the [operator](../Rati/Condensation/BitMoment.lean) $X\,d/dX-r$ a total of $k$ times.

* At $p$ the result is $(-r)^k q$ because all derivatives through order $k$ vanish.
* On a monomial of degree $r+jd$ the multiplier is $(jd)^k$.

Comparing the residue-$r$ coefficients, and writing $c_r=A/2^h$, gives the [finite constraint](../Rati/Condensation/BitResidue.lean)

$$
\left(\frac{b}{\gcd(b,r)}\right)^k \mid A .
$$

If $b\nmid r$, arbitrarily large $k$ force $A=0$. [`reduce_odd`](../Rati/Condensation/BitReduction.lean) puts the remaining terms back together.

For the second example in the opening table, $c_1=3$ and $b=3$. Order three would require $9\mid3$. Order two is possible since $4X-2-2X^4$ has value $3p-2$ and zero derivative at the cube root. The interpolation argument repairs this representative before using it as a probability. See [`cube_two_exists`](../Rati/Condensation/CubePair.lean).

## Verified boundary

The results above are existence and impossibility theorems in Lean. The row tests are conditional on the stated common-part hypotheses. The length extension is unconditional. These proofs do not optimize the first successful length. The [short-seed theorem](CONDENSATION_RATE.md) gives a positive inspection fraction for copying $1/\sqrt2$ and bounds every limiting fraction from above. The endpoint and residue bounds apply at individual finite orders. They are necessary conditions. With unit endpoints the [higher derivative test](CONDENSATION_ORDERS.md) gives a necessary and sufficient condition.
