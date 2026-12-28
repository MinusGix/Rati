# Copying without a fair coin

Consider a bias $p$ between $0.328$ and $0.329$ satisfying

$$
Q(p)=0,\qquad Q(X)=1+13X-90X^2+150X^3-75X^4.
$$

A deterministic function of a word of these bits can append another word of the **same** bias. On any sufficiently small fixed fraction of positions the pairs have exactly the law of independent pairs of independent $p$-bits. Yet no finite input word has **any** event of rational probability strictly between zero and one. In particular there is no fair bit, even if we dispense with all inspection requirements.

The [Lean witness](../Rati/Condensation/QuarticCopy.lean) proves existence in that interval by a sign change. The [arithmetic certificate](../Rati/Condensation/QuarticBit.lean) is short.

* $Q(0)=1$ and $Q(1)=-1$. Modulo two, $Q$ keeps its degree and becomes the irreducible $X^4+X+1$.
* The [copy test](CONDENSATION_BITS.md) holds over the integers,
  $$
  (-220+2800X-4400X^2)Q+
  (17+240X-1250X^2+1100X^3)Q'=1.
  $$
* The coefficients $13$ and $-90$ are coprime. The [denominator test](../Rati/Condensation/BitRationalValue.lean) forces every rational number in $\mathbb Z[p]$ to be an integer. Every event on a finite word has probability in this ring. The event that all $m$ inputs are true also rules out a rational $p^m$ for every $m>0$.

The [cube root of half](../Rati/Condensation/RadicalFair.lean) gives the reverse separation. Three true bits yield a fair coin, but the source cannot copy itself even through two inspected positions. The equivalence for [rational finite alphabets](CONDENSATION_RATIONAL.md) really uses rationality.

## The general theorem

Let $J$ be a bit of bias $0<p<1$ recoverable from each of two reports. Assume $I(X;Y)=H(J)$ and let $K$ be any finite channel on the source states. At zero price, the [direct test](CONDENSATION_ROWS.md#a-common-reduction-for-all-finite-channels) requires the rows to depend only on $J$ and the output to recover $J$. One code must serve **all** tuples through the requested size, including simulation of its full public message.

[`bit_fraction_iff`](../Rati/Condensation/BitFraction.lean) proves that the following conditions are equivalent.

1. Arbitrarily high inspection orders work for free at some positive lengths.
2. Some integer $L>0$ works for **every** $r\ge1$ and **every** $n\ge Lr$ at price exactly zero.

For copying $J$ itself, [one successful pair](CONDENSATION_COPY.md) is equivalent to both. For a general channel, `bit_fraction_test` gives the [conjugate criterion](CONDENSATION_ORDERS.md#all-fixed-orders-together) including the deterministic case. In particular there is no third case of unbounded but necessarily sublinear free orders for a common bit.

For a full-support finite tag law $\kappa$, [`bit_short_iff`](../Rati/Condensation/BitSeedLength.lean) gives a stronger sampling statement. In the repeatable case we can inspect any $r$ of the input letters and, separately, any $r$ of the $n$ outputs. Those output letters are independent draws of $\kappa$ independent of the inspected inputs. For a nonconstant tag, the [optimal input length](CONDENSATION_RATE.md#the-cost-in-source-letters) is $\Theta(r\log(en/r))$ uniformly for $2\le r\le n$.

## The role of the other roots

Start with a repeatable tag. For the nontrivial case let $Q$ now denote the primitive irreducible polynomial of the bias, with both endpoints units. Choose integer polynomials representing the tag probabilities. At **every** real conjugate $z_i$ in $(0,1)$ these give a positive law $\rho_i$ on the same alphabet. Use $q_i$ for the vector at any root, allowing complex values. At $p$ the vector is $\kappa$.

The construction needs to estimate many products $h_d(i)=\prod_j q_i(d_j)$ at once. The [key lemma](../Rati/Condensation/ConjugateGrid.lean) uses $O(s)$ inputs for all lists $d$ of length at most $s$. The [estimates](../Rati/Condensation/ProductEstimates.lean) $v_d(x)$ have three properties.

* They are integer multiples of $N^{-Cs}$ in a suitable base $N$.
* Even conditional on any $s$ input letters, their means are exactly $h_d(p)$, writing $p$ for the principal node.
* For each entire input $x$ there are **common** nonnegative weights $w_i(x)$ on the interior roots, summing to one, with
  $$
  \left|v_d(x)-\sum_i w_i(x)h_d(i)\right|\le 2^{-s}\qquad\text{for every }d.
  $$

Why a mixture? An integer polynomial with an exact mean at one root also obeys its conjugate equations. If two interior roots give different tag probabilities, uniform closeness to only one of them can be impossible. Allowing the same mixture for every test keeps us close to the moments of a genuine probability law.

### Exactness near agreement

The [diagonal identity](CONDENSATION_ORDERS.md#why-all-orders-collapse-to-one-identity) supplies an integer polynomial comparison $W$ with $W(z_i,z_i)=1$. If $W(z_i,z_j)\ne0$, then $q_i=q_j$. This [compares whole vectors](../Rati/Condensation/RootComparisons.lean) even at nonreal roots.

Put $t=2s$. Use $8t$ slots, initially filled with roots. We want a polynomial equal to $h_d(i)$ whenever all but at most $t$ slots hold $z_i$. Its degree in **each** slot must stay bounded independently of $s$.

1. [Choose a graph](../Rati/Condensation/SparsePairs.lean) of degree at most $2048$ meeting every rectangle with both sides of size at least $2t$.
2. On each edge expand $1=W+(1-W)$. In any pattern with nonzero weight, equal roots always pass the comparison, and passage forces equal profiles.
3. From the pattern alone [choose $t$ distinct slots](../Rati/Condensation/ConsensusSlots.lean) with the majority profile whenever at most $t$ roots disagree. Indeed, the wrong profiles form a union of components of passing edges of total size at most $t$. A largest such union of size at most $4t$ has size less than $3t$ by the rectangle property. It must already contain every such union of size at most $t$.
4. Read one factor of the product per selected slot and sum with the pattern weights. They sum to one. This gives the [required polynomial](../Rati/Condensation/ConsensusPolynomial.lean). The degree bound follows from the graph degree and using each selected slot only once.

### Replacing a slot by real inputs

A [fixed block](../Rati/Condensation/LocalInterpolation.lean) of bits returns weights $U_i(x)$ of sum one. Averaging at bias $z_j$ yields $\mathbb E_{z_j}U_i=\mathbf1_{i=j}$, where for complex $z_j$ the expectation means polynomial evaluation. On each actual input these weights are uniformly close to a point mass at some interior node. They can be signed or complex. The finitely many required power moments $\sum_i U_i(x)z_i^k$ lie on a real grid.

* [Likelihood comparisons](../Rati/Condensation/CoinAffinity.lean) distinguish the interior laws on a long fixed block. At any other root, $|z|+|1-z|>1$. The sum of the absolute word weights grows exponentially. Using their conjugate phases gives a [small pointwise correction](../Rati/Condensation/RootDamping.lean) with mean one there. [Interpolation](../Rati/Condensation/DualCorrection.lean) restores the exact identity at all nodes.
* Since $Q(0)$ is a unit, one may [move low powers into a high window](../Rati/Condensation/HighPowers.lean) using integer coefficients. The gcd $g$ in the representation of one gives $\gcd(Q,g)=1$ in the Bézout sense over $\mathbb Z[X]$. For any base $N>1$ divisible by $g$, round in that window and [correct the mean on fresh inputs](../Rati/Condensation/GridRepair.lean). The accuracy can be chosen before fixing the block size.

Substitute independent blocks for the slots, summing the polynomial against the product of their weights. After fixing $s$ bits, all but at most $s$ slots average to the principal point mass. Near agreement therefore gives the **exact** conditional mean.

### Keeping the estimates bounded

Away from agreement the polynomial might be huge. First [send the exterior nodes to a fixed interior node](../Rati/Condensation/BlurChannel.lean) and add a small amount of uniform noise. After averaging against a block this gives genuine probabilities. Take a [majority vote](../Rati/Condensation/VoteMixture.lean) with a fixed fallback. Its law supplies the same weights $w_i(x)$ for every product. [Restoring the exact polynomial](../Rati/Condensation/VotePatch.lean) on assignments with at most $t$ exceptions changes the average by at most $4^{-t}$ on every input.

There is one final issue. The vote can spoil the grid. Expand the change from the integer polynomial using indicators of individual assignments outside the agreement region. On each such assignment [pick $s+1$ disjoint pairs of unequal slots](../Rati/Condensation/VanishingPairs.lean). Multiply the indicator by the product of their differences divided by its value there. Now every term retains a factor that vanishes identically on assignments with at most $s$ exceptions. [Rounding the coefficients](../Rati/Condensation/RoundedResponse.lean) leaves the protected values intact. There are only exponentially many terms and their individual responses are at most exponential, so linearly many digits suffice. Taking real parts gives the claimed grid and accuracy.

## Turning moments into a word

Use one indicator for each position and each nondefault letter. Products of indicators determine the tuple laws. [Impossible products](../Rati/Condensation/LetterInverse.lean) have zero error and every subset of a feasible product stays feasible. This lets the same integer inclusion-exclusion inverse work on any finite alphabet.

With a [budget](../Rati/Condensation/LetterBudget.lean) $b=O(r\log(en/r))$ the number of tests and the cost of the low-degree concentration bound are at most $N^b$. [Reserve](../Rati/Condensation/MixtureReserve.lean) mass $N^{-2b}$ on each sparse word, represent the remaining moments by a short list, and round the list down. Estimates within $N^{-6b}$ of the common mixture allow [exact integer corrections](../Rati/Condensation/LetterSampler.lean) covered by the reserve. This yields a [table](../Rati/Condensation/ShortTables.lean) indexed by $O(b)$ uniform digits.

**Where do the digits come from?**

* If $g>1$, the [denominator criterion](../Rati/Condensation/BitUniform.lean) gives a uniform draw of size $g$. [Isolated indices](../Rati/Condensation/HiddenDigits.lean) cost only linearly many further inputs.
* If $g=1$, build both binary and ternary tables. The endpoint conditions supply a [five-letter draw](../Rati/Condensation/MixedAlphabet.lean) with weights $(a,a,b,b,b)$ for positive $a,b$. Request enough independent such draws that either the pair class or the triple class must occur often enough. Choose the table using **only the class pattern**. Within the chosen class the digits are uniform. [Redrawing within a class](../Rati/Condensation/GatedIndex.lean) proves the required cancellation even when some input blocks are inspected. [Either table](../Rati/Condensation/ChoosingTables.lean) gives the same requested conditional moments.

This last case is essential for the quartic. It gives a choice between two conditional indices without ever producing a fair coin unconditionally. [`repeatable_short`](../Rati/Condensation/TableSeeds.lean) combines the cases. For a channel, [draw an entire random rule](../Rati/Condensation/RepeatableRules.lean) on the finite state space and evaluate it on each inspected state.

## Verified boundary

The [public examples](../examples/Condensation.lean) check the theorem, the sharper separate inspections, the product estimates and the quartic separation. The construction proves existence with constants depending on the fixed laws. It does not give an efficient table algorithm, the best inspection fraction, or the leading constant in the seed length. [The finite-alphabet proof](CONDENSATION_FRACTION.md) extends the equivalence and the sharp order of the seed length to **all finite common alphabets**.
