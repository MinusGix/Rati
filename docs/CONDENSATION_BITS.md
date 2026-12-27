# Which biased bits can copy themselves?

Both readers know an iid bit word of bias $0<p<1$. A deterministic rule adds a second bit at every position. On **any** two positions we want the four bits to be exactly independent with this same bias. The rule may use the whole word. It has no outside random seed.

[One successful pair](CONDENSATION_COPY.md) gives every fixed inspection order at all sufficiently large lengths. The same test decides whether one can append this label at literally zero cost in the [two-reader problem](CONDENSATION_ZERO.md), including with independent finite private masks.

For **other label laws**, see the [row criteria](CONDENSATION_ROWS.md). The [general order test](CONDENSATION_ORDERS.md) classifies all finite labels at every bias for unbounded orders. An extra bit of a different bias can stop at any prescribed positive order on the same cube-root source.

## The test

A transcendental bias fails. For an algebraic bias take its primitive irreducible polynomial $Q\in\mathbb Z[X]$ of either sign. Keep **integer** coefficients throughout. There are three tests.

$$
\boxed{\quad |Q(0)|=1,\qquad |Q(1)|=1,\qquad WQ+BQ'=1
       \text{ for some }W,B\in\mathbb Z[X].\quad}
$$

All three are necessary and sufficient. Bézout over the rationals would lose the force of the last test. These are the [`Passes` conditions](../Rati/Condensation/BitTest.lean). The [classification](../Rati/Condensation/BitCopy.lean) has several forms.

* `bit_pair_iff` finds an irreducible witness from any successful pair.
* `bit_irreducible_iff` uses a given irreducible polynomial. If a test fails, `failed_bit_iff` gives the exact cutoff of one for every $n\ge 2$.
* `bit_orders_iff` allows **any** passing polynomial with root $p$ as a positive certificate. Even a reducible polynomial works.

The tests decide existence. The Lean proofs construct rules by existence arguments. The [six-input example](CONDENSATION_COPY.md) has a much smaller explicit rule than the general construction guarantees. For **every** bias the [same copy test decides a positive fraction](CONDENSATION_RATE.md). A [quartic example](CONDENSATION_CONSENSUS.md) can copy itself at a positive fraction even though it cannot produce a single fair bit. The shortest possible lengths remain open here.

## A family with a closed form

Suppose $p^d=q\in\mathbb Q$ for some positive integer $d$. [`rational_power_iff`](../Rati/Condensation/RadicalCopy.lean) says that copying is possible exactly when

$$
d=2^k s,\qquad q=2^{-s}\qquad (k\ge0,\ s\ge1).
$$

For example, with $p^d=1/2$ only $d=1,2,4,8,\ldots$ work. For **every** $d$ the all-true word of length $d$ gives a fair draw. When $d=3$ one can therefore supply fair tags at a positive fraction of positions, although even two copies of the original bias are impossible. [`cube_gap`](../Rati/Condensation/RadicalFair.lean) separates the two conditions that coincide for [rational shared laws](CONDENSATION_RATIONAL.md).

Here is how the exponent enters the test.

1. If $e$ is the field degree of $p$, taking norms in $\mathbb Q(p)$ gives $p^e=|\operatorname{Norm}(p)|$. Both positive numbers have the same $d$th power. Hence $p^e$ is rational, $e$ divides $d$ by division with remainder, and $X^e-p^e$ is the monic minimal polynomial. [The two endpoints](../Rati/Condensation/BitRationalPower.lean) force $p^e=1/2$.
2. For a prime $M$, $1-MX^e$ is [irreducible](../Rati/Condensation/BitRadical.lean) by reversal and Eisenstein. Modulo this polynomial both $M$ and $X$ are units. The derivative test reduces to invertibility of $e$. A prime divisor of $e$ other than $M$ rules out the Bézout identity by reduction modulo that prime. Powers of $M$ work. [`radical_passes`](../Rati/Condensation/BitRadicalTest.lean) puts the tests together.

## Why a derivative occurs

Fixing one input in a [successful pair](../Rati/Condensation/DrawSupply.lean) yields a single bit-valued function of the other inputs. Its success probability $F(x)$ at bias $x$ is an integer polynomial, a sum of terms $x^i(1-x)^{m-i}$. At $p$ it has the right law and remains unchanged when **any** one of its remaining inputs is fixed. Consequently

$$
F(p)=p,\quad F'(p)=0,\quad F(0),F(1)\in\{0,1\}.
$$

See [`flat_event` and `witness`](../Rati/Condensation/BitEvent.lean). Write $X-F=QG$ and $F'=QH$. Differentiating gives the [integer identity](../Rati/Condensation/BitNecessary.lean)

$$
1=Q(H+G')+GQ'.
$$

At an endpoint $e$, either $e-F(e)=\pm1$, forcing $Q(e)$ to be a unit, or $G(e)=0$ since $Q(e)\ne 0$. In that case the identity forces exactly the same conclusion.

## From one cancellation to independence of each input

The hard direction starts with a polynomial having zero **total** response. For an arbitrary Boolean function with probability polynomial $F$, the [identity](../Rati/Condensation/BitResponse.lean) is

$$
\sum_i\operatorname{Cov}(f(X),X_i)=p(1-p)F'(p).
$$

The summands can have either sign. We need each summand to vanish individually.

### Make a probability polynomial

Let $T=X(1-X)$. The endpoint tests give $1-Q^2=TU$. Then $V=TU^2+Q^2$ is [strictly positive](../Rati/Condensation/BitInverse.lean) on the closed interval and $TV=1$ at every root of $Q$. Using the Bézout coefficient $B$, set

$$
A=TV^2BQ,\qquad R=(1-A^2T^m)^k,\qquad F=X-TAR .
$$

Choose first $m$ and then $k$ large enough that $|AR|<1$ on $[0,1]$. [Compactness](../Rati/Condensation/PolynomialDamping.lean) allows one choice at every point. At each root $A=0$ and $R=1$, so $F$ fixes the root and $F'=1-(TV)^2BQ'=0$. Both $F/X$ and $(1-F)/(1-X)$ are [strictly positive](../Rati/Condensation/BitFixedPoint.lean) on the closed interval.

To pass to actual words, expand $P=\sum_j a_j X^j$ in the degree-$n$ basis $X^{n-k}(1-X)^k$. The [integer coefficient](../Rati/Condensation/BernsteinCount.lean) at $k$ is the required count of words with $k$ false bits, $\sum_j a_j \binom{n-j}{k}$. Dividing by $\binom nk$ gives $P(1-k/n)$ up to [error](../Rati/Condensation/BernsteinError.lean) at most $\sum_j j^2|a_j|/n$ for $n$ large enough. Strict positivity and [removing endpoint factors](../Rati/Condensation/BernsteinPositive.lean) therefore give nonnegative counts. For polynomials summing to one the counts fill each layer exactly. [`partition`](../Rati/Condensation/BitPartition.lean) realizes all the labels with one deterministic function, with the specified probability polynomials at every bias.

### Pick inputs without a uniform seed

We need two functions of a **single** seed word that have the same law but disagree on every word. The endpoint tests alone suffice. Put $D=1-2T$, $S=D^m$, $G=\sum_{i<m}D^i$, with $m$ larger than the maximum of $V$. Make [five branches](../Rati/Condensation/BitSelector.lean) of probabilities

$$
A,\ A,\ B,\ B,\ S,\qquad A=T(G-VS),\quad B=TVS .
$$

They sum to one. At every root of $Q$, $B=S$. Read the branches in the two ways below.

| Branch | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| First output | 0 | 1 | 0 | 1 | 2 |
| Second output | 1 | 0 | 1 | 2 | 0 |

Encode the inputs of $f$ by distinct $k$-bit strings. Each bit of an address chooses which output of its seed word to use, giving a location in a fresh array of $3^k$ bits. Distinct strings choose distinct locations on **every** sample. Each string chooses its location with the same distribution. See [`isolate_of_pair`](../Rati/Condensation/SelectSlots.lean).

* Fixing a seed bit is harmless since even fixing the entire seed leaves the data iid.
* For a given data bit the covariance equals the common probability of choosing it times the **sum** of the original covariances. That sum vanishes.

This [selection argument](../Rati/Condensation/SelectionDraw.lean) works on general finite alphabets. [`Passes.isolated`](../Rati/Condensation/BitRules.lean) gives the required isolated bit. Now apply the [one-draw reduction](CONDENSATION_COPY.md#a-local-test-for-a-simultaneous-problem).

Three output symbols are sharp for this seed problem. [`two_draws_iff`](../Rati/Condensation/DisjointDraws.lean) identifies the binary case with an exactly fair draw. At $p^2+p=1$ both endpoint tests pass, yet $p$ is an algebraic integer. Any rational event probability must then be an integer. [`three_needed`](../Rati/Condensation/ThreeDraws.lean) verifies the separation.

## One rule for several biases

Suppose the rule knows a set of possible biases but cannot depend on the actual bias. [`common_bit_iff`](../Rati/Condensation/BitFamily.lean) says that the biases must be roots of **one** passing polynomial. This is sufficient because the construction above works at all the roots simultaneously. [`common_all_iff`](../Rati/Condensation/CommonCopy.lean) promotes one common pair to common rules at every fixed order for all sufficiently large lengths.

There is also a [pairwise test](../Rati/Condensation/BitCompatibility.lean). The set must be finite, and every pair of biases, repetitions included, must admit a common rule. Each pair may have its own rule in this test. For distinct irreducible polynomials $A,B$, each has to pass individually, and $UA+VB=1$ must hold over the integers. This is the [product criterion](../Rati/Condensation/BitProduct.lean).

Compatibility is **not transitive**. Consider

$$
1/2,\qquad 2^{-1/2},\qquad 2^{-1/4}.
$$

Each consecutive pair shares a rule. The first and third cannot. Their polynomials $1-2X$ and $1-2X^4$ have a common root modulo $7$ at $X=4$. More generally, among distinct biases $2^{-1/2^k}$ only neighbors can share a rule. See [`shared_radicals` and `three_radicals`](../Rati/Condensation/RadicalFamily.lean) and the [integer calculation](../Rati/Condensation/RadicalCompare.lean).

## Connection with Bernoulli measures

Events decided by finite words are the clopen sets of the infinite bit space. For algebraic biases, the endpoint conditions are exactly the classical **refinability** test for the Bernoulli measure. They are also precisely what allows two equal-law functions of one word to disagree everywhere, by [`disjoint_draws_iff`](../Rati/Condensation/DisjointDraws.lean). The derivative test explains why refinability alone can fall short for copying.

For the classical results see Akin, Dougherty, Mauldin and Yingst on [refinability, Theorem 6.8](https://math.unt.edu/~mauldin/papers/no142.pdf#page=47) and [partition polynomials, Theorems 6.1 and 6.2](https://math.unt.edu/~mauldin/papers/no142.pdf#page=43). These links give mathematical context. The Lean proofs use finite words directly and assume no external theorem on Bernoulli measures. The [examples](../examples/Condensation.lean) exercise the statements in `CondensationExamples.Words`.
