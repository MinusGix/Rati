# A finite test for the price of inspecting a fraction of a word

Two readers both see the same letter. Ask for the letter and an independent fair bit at every inspected position. One public message must work for **every** choice of up to $k$ positions out of $n$. It must give exactly the requested experiment on those positions, including [simulation of the full public message](CONDENSATION_GENERAL.md).

Suppose the three letters have relative weights $2,3,5$. Some fixed positive fraction of the positions can be inspected for free. Change the weights to $1,3,6$ and even a **single** position costs something, at every length. Yet on sufficiently long words a small fixed fraction still costs exponentially little in total.

Both tables have total weight ten. The distinction is visible in three products.

| Weights | Products of distinct entries | Gcd | Free extra uniform labels |
| --- | --- | --- | --- |
| $2,3,5$ | $6,10,15$ | $1$ | Any size of the form $2^a5^b$ |
| $1,3,6$ | $3,6,18$ | $3$ | Only size one |

The [examples](../examples/Condensation.lean) run these tests in `CondensationExamples.Words.Tables`. They also prove both fair-bit claims in the Lean kernel. The distinction concerns price. The laws on inspected tuples are exact in all cases.

## Running the test

Use the original [positive rational support table](../Rati/Condensation/Check.lean) `t : Weights E`, two reports `x : Bool → E → X`, and a [rational channel](../Rati/Learning/Channel.lean) `K : Channel E D ℚ`. The row weights may be unnormalized. Rows with identical reports are allowed. The channel may have unused output columns.

* `t.freeTest x K` decides whether arbitrarily large orders of free inspection are possible. This is equivalent to the existence of a single integer $L>0$ such that every $k\ge 1$ and every $n\ge Lk$ work for free.
* `t.priceClass x K` returns one of the three outcomes below. It uses just components, rational arithmetic, gcds and the prime divisors of two integers. It does not search over word lengths, alphabets for the public message or codes.

Write $V$ for **total** cost in nats and $R$ for the [unrestricted limiting price per letter](CONDENSATION_BLOCKS.md). Let $Q$ be the least common multiple of all denominators in $K$, and $N$ the reduced denominator of the shared letter distribution defined below.

| Outcome | What Lean guarantees |
| --- | --- |
| `.free` | $V=0$ is possible for all $k\ge 1$ and $n\ge Lk$. |
| `.exponential` | $R=0$. For some $\delta,c,A>0$, at all sufficiently large $n$ and $1\le k\le\delta n$ with $2^k\ge Q$, every code costs at least $1/(2N^n Q^k)$ and some code costs at most $A e^{-cn}$. |
| `.gap` | For **every** $\tau>0$ there is a $c_\tau>0$ such that all codes cost at least $n(R+c_\tau)$ whenever $2\le k\le n$ and $k\ge\tau n$. |

See [CheckFree](../Rati/Condensation/CheckFree.lean), [CheckPrice](../Rati/Condensation/CheckPrice.lean) and [PriceBounds](../Rati/Condensation/PriceBounds.lean). The two exponents in the middle case need not agree. The same conclusions hold for independent private masks of arbitrary finite sizes and biases at each length. In fact, [every refinement preserving the mutual information](../Rati/Condensation/ZeroRefinement.lean) has the same literal zero test at each positive length and order, provided each reader can still recover its original report. The price bounds also hold for these refinements.

## How it decides

1. Find the [connected components](../Rati/Condensation/Components.lean) $J$ of the two reports. Check that the reports are independent conditional on $J$ using `t.failures x`. Check that rows of $K$ within each component are identical, and that rows in different components have disjoint supports. Failure of any test gives `.gap`.
2. Normalize the **total weight of each component**. Write its probability as $W_i/N$, using the smallest common denominator. Compute
   $$
   g=\gcd_{i\ne j}(W_iW_j),\qquad
   B=\begin{cases}N&g=1,\\1&g\ne1.\end{cases}
   $$
   The empty gcd is zero. Thus a single component has $B=1$.
3. If every prime divisor of $Q$ divides $B$, return `.free`. Otherwise return `.exponential` for more than one component, and `.gap` for one component.

Step 1 is exactly the condition that the direct price is zero. [FactRows](../Rati/Condensation/FactRows.lean) proves that the two row conditions capture equivalence to $J$ for every decision problem. In particular the output may split a component into sublabels with probabilities that vary by component. Step 3 asks whether **each transition probability** is a multiple of $1/B^m$ for some common $m\ge 0$. For $B=1$ this requires deterministic rows. See [RationalCounts](../Rati/Condensation/RationalCounts.lean) and [CheckRows](../Rati/Condensation/CheckRows.lean).

The main theorem [`rational_fraction_iff`](../Rati/Condensation/RationalZero.lean) only needs a rational law for the shared letter. The underlying law and the requested probabilities may be real. The executable test takes rational inputs throughout.

## Why a single order can decide the question

Literal zero forces a [deterministic map of the shared word](CONDENSATION_ZERO.md#the-common-word-is-the-only-source-of-free-randomness). Fixing the first letter leaves $n-1$ letters of denominator $N$. Even one free inspection therefore forces all transition probabilities to be multiples of $1/N^{n-1}$. When $g=1$ this is sufficient for a positive fraction, by the construction below.

When $g\ne1$, some prime $p$ divides all weights except one. For a single nontrivial entry $s/Q$ the [divisibility argument](CONDENSATION_ZERO.md#a-length-independent-obstruction) forces $p^k\mid s$ or $p^k\mid Q-s$. In particular $2^k<Q$. Thus a single successful inspection order $k\ge1$ with $2^k\ge Q$, at **any** positive length, implies success on a fixed positive fraction. See [`ExactCode.zero_fraction`](../Rati/Condensation/ZeroCeiling.lean) and [`freeTest_order`](../Rati/Condensation/CheckFree.lean).

For the middle price bound, the common and output letter together have denominator dividing $NQ$. Deterministic word probabilities have denominator dividing $N^n$. For $k\le n$ both tuple laws lie on a grid of mesh $1/(N^nQ^k)$. [Rounding a code](../Rati/Condensation/RowGap.lean) moves any tuple probability by at most $2V$, so falling strictly below half the mesh would force a free code. The upper bound follows from [relabeling the informative common part](CONDENSATION_LABELS.md).

## The equal-weight partition behind sufficiency

A separate [uniform draw theorem](../Rati/Condensation/DrawCriterion.lean) explains the gcd. For a rational law with $N>1$, a deterministic map of a finite iid word can give **some** uniform draw on at least two outcomes exactly when $g=1$. In that case it can give a uniform draw on $N$ outcomes.

This has a direct counterpart in the theory of Bernoulli measures on Cantor space. The condition $g=1$ is the **Weak Divisibility Condition** of Akin, Dougherty, Mauldin and Yingst. Their [Theorems 5.6 and 5.9](https://math.unt.edu/~mauldin/papers/no142.pdf#page=38) give the obstruction and the equivalence with a uniform Bernoulli measure under continuous maps. A finite partition into equal-weight word classes supplies such a map by applying it on disjoint blocks. Conversely, one output letter of a continuous map on the compact product depends on finitely many inputs. This explains the overlap with the finite draw theorem. The Lean proof below works directly with finite words. The additional inspection requirement in Rati is that the labels work simultaneously with the original inputs on every chosen tuple, with the entire public message simulable.

For necessity, if a prime divides the gcd, just one letter survives modulo that prime. The group containing the constant word on that letter has nonzero weight modulo the prime. Every other group has weight zero modulo the prime.

For sufficiency, the problem is to divide indivisible word atoms into $N$ groups with exactly equal integer weight. Here is the construction in [`word_partition`](../Rati/Condensation/WordReserve.lean). Write $H=\max_i W_i$, $M=H^2$, and $v_{ij}=W_iW_j$ for ordered pairs with $i\ne j$. Use words of length $2(3+2s)$ for a sufficiently large $s$. The heaviest atom has weight $M^{3+2s}$.

1. **Which corrections are needed?** Set aside equally many special words for every group. [Place each remaining atom in a lightest group](../Rati/Condensation/GreedyWeights.lean). The error of any group is at most the heaviest atom.
2. **How can we correct any such integer error?** Use the weights
   $$
   v_{ij}^{3+2t}M^{2(s-t)},\qquad 0\le t\le s.
   $$
   Every allowed error is a signed sum of these weights with each coefficient bounded by $C(s+1)$ for a fixed $C$. The top powers $v_{ij}^{3+2s}$ have gcd one. Use [Bézout coefficients reduced modulo $M^2$](../Rati/Condensation/IntegerWeights.lean) to match the error modulo $M^2$, subtract and divide by $M^2$. Repeat one level down. The normalized error grows by at most a constant per level. A fixed Bézout identity for the cubes handles the last level. See [WeightLayers](../Rati/Condensation/WeightLayers.lean).
3. **Where do these atoms come from?** Start the word with the pair $(i,j)$. Append two tracks. Each has $t$ ordinary copies of $(i,j)$ followed by $s-t$ pairs of a heaviest letter with itself. Insert one reversed pair $(j,i)$ anywhere in each track. The two [markers](../Rati/Condensation/MarkedPairs.lean) are recoverable, giving $(s+1)^2$ distinct words of the required weight for each pair and level. This is enough to reserve $(N+1)C(s+1)$ per group.
4. **Why can the transfers be realized simultaneously?** All group errors sum to zero. Use one group to balance the sum of the coefficients for every kind of word. This leaves its total correction correct and fits the reserve. [Reassign](../Rati/Condensation/WeightTransfer.lean) the individual reserved words to obtain [exact balance](../Rati/Condensation/BalanceWeights.lean).

Finally use a uniform draw from each disjoint block of a fixed length. The [uniform construction](CONDENSATION_ZERO.md#why-the-construction-works-for-composite-alphabet-sizes) supplies sufficiently many uniform labels per block. A set of $k$ inspected positions touches at most $k$ blocks. [SupplyBlocks](../Rati/Condensation/SupplyBlocks.lean) handles the last partial block and [ChannelRows](../Rati/Condensation/ChannelRows.lean) converts the draws into the requested rows.

For a nontrivial rational alphabet this same gcd also decides [whether a second track of the **same** law can be free on pairs](CONDENSATION_COPY.md). Here the two-position test is sufficient even if $N$ is large. The [opposite restriction](CONDENSATION_ROWS.md#rational-labels-at-any-bias), rational target probabilities with any shared bit, also makes unbounded orders equivalent to a positive fraction. For arbitrary real source weights, the [finite-alphabet test](CONDENSATION_FRACTION.md) distinguishes these two questions. The equivalence of copying with a uniform draw depends on source rationality. The [cube root of one half](CONDENSATION_BITS.md#a-family-with-a-closed-form) produces fair bits but fails the pair test.

The test is executable. The proof supplies existence of a positive fraction. Finding the largest possible fraction, the shortest block, or an efficient encoder remains a separate problem.
