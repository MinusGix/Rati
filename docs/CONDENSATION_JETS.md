# How many inspections can one probability survive?

A shared letter has a finite alphabet $E$ with probabilities $s_i>0$. Write $A=\mathbb Z[s_i:i\in E]$. Given a real number $q$, can we find a finite word of independent letters and an **integer score** with conditional mean $q$ after seeing any $r$ of its positions? The score may be negative. An event is the special case where all scores are zero or one.

Call the set of such means $A_r$. The offset matters. An additional label inspected at one position must hide from the other $r$ letters in an inspection of **$k=r+1$** positions. The [row reduction](CONDENSATION_ROWS.md#a-common-reduction-for-all-finite-channels) makes this precise.

A concrete consequence is that the shared bit $p=2^{-1/3}$ can produce a fair tag for a positive fraction of the word. Yet **every interval** around a fair tag contains biases with each finite cutoff $1,2,3,\ldots$. The [dense hierarchy](../Rati/Condensation/DenseHierarchy.lean) holds in every open subinterval of $(0,1)$.

With **unknown** tag bias the question changes. A sample can identify the order pointwise if we are promised that a finite word supplies the tag. Without that promise the cubic source has [optimal pointwise success approaching one half](CONDENSATION_LEARNING.md) and no positive uniform guarantee.

## The polynomial test

Use one variable per letter. In $\mathbb R[X_i:i\in E]$ let $I_s=(X_i-s_i:i\in E)$. Then

$$
\boxed{\quad q\in A_r\quad\Longleftrightarrow\quad
  \exists P\in\mathbb Z[X_i:i\in E],\qquad P-q\in I_s^{r+1}.\quad}
$$

In other words $P(s)=q$ and **all** Taylor terms of total degree $1$ through $r$ vanish. The integer coefficients matter. The constant polynomial $q$ is available only for integers. [`signed_contact_iff`](../Rati/Condensation/SignedContact.lean) uses [ideal membership](../Rati/Condensation/PointIdeal.lean) as the definition of contact. The result covers every finite law, including transcendental weights.

For an actual event we also have to check signs. Form the set

$$
Y_s=\{y\in\mathbb R_{\ge0}^E:\quad
  \forall F\in\mathbb Z[X_i:i\in E],\ F(s)=0\implies F(y)=0\}.
$$

The relation $\sum X_i-1=0$ puts every $y$ in the simplex. Zero coordinates are allowed. [These points](../Rati/Condensation/ProbabilityLocus.lean) correspond exactly to the real homomorphisms on $A$ taking all $s_i$ to nonnegative values. Two polynomials agreeing at $s$ agree on $Y_s$.

Assume the [mixing ideal](CONDENSATION_FRACTION.md#the-test-on-a-common-source) $(s_i s_j:i\ne j)$ equals $A$. For **$r\ge1$**, a nonconstant event of mass $q$ exists exactly when the polynomial test holds and

$$
0<P(y)<1\qquad (y\in Y_s).
$$

The polynomial $1-P$ works for the complement. For a finite tag law, choose a polynomial separately for each positive mass and check just the strict lower bound. Their sum is one on $Y_s$. For general channels with the stated common part also require zero [direct price](CONDENSATION_LABELS.md) and apply the same test to every positive entry of every row. The polynomials may be unrelated, even for entries in the same row. [`finite_order_polynomial_iff` and `finite_tag_order_iff`](../Rati/Condensation/FiniteJetRows.lean) combine these tests with [deterministic sampling](CONDENSATION_SAMPLING.md).

The same criteria hold for $r=0$ if the entries are algebraic. For transcendental entries the strict signs remain sufficient there. A single letter event can vanish at a boundary specialization, so necessity of strict signs would be false in general. A [shared bit with unit endpoints](CONDENSATION_ORDERS.md#a-given-order) has a simpler derivative test.

## Why Taylor coefficients capture conditional means

* **From a word to a polynomial.** Write the mean as a sum over words of the score times a product of letter weights. [Replace one variable](../Rati/Condensation/ScoreContact.lean) by $X_i+1-\sum_j X_j$ so that the variables formally sum to one. Expanding around $s$, every term of degree at most $r$ in the centered mean tests at most $r$ letters. Each such term vanishes. The correction handles even directions that leave the simplex.
* **From a polynomial to a word.** Reserve a disjoint block of letters for each variable $X_i$ and [test for letter $i$](../Rati/Condensation/LetterProjection.lean) there. The [one-variable construction](../Rati/Condensation/BitPolar.lean) applied separately on each block gives a linear evaluation that takes integer polynomials to [integer scores](../Rati/Condensation/PolynomialScore.lean). For a product of shifted powers $\prod_i (X_i-s_i)^{a_i}$, fewer than $\sum_i a_i$ inspections leave at least one contributing block with too few inspected positions. [Independence](../Rati/Condensation/PolarBlocks.lean) makes the conditional mean zero. [Induction on the ideal power](../Rati/Condensation/ContactOrder.lean) extends this argument to every polynomial in $I_s^{r+1}$. One sufficiently large block size suffices.

## What survives every order

The [signed means form decreasing subrings](../Rati/Condensation/SignedRing.lean). Independent blocks multiply the conditional means. The first step already forces algebraicity over $\mathbb Q$. At the other end of the sequence,

$$
A=A_0\supseteq A_1\supseteq A_2\supseteq\cdots,\qquad
\boxed{\quad\bigcap_{r\ge0} A_r=A\cap L_\sigma.\quad}
$$

Here $L_\sigma$ is the [number field defined by integral comparisons](CONDENSATION_FRACTION.md#why-just-one-number-field). [`signed_intersection`](../Rati/Condensation/SignedIntersection.lean) again holds **without a mixing assumption**. Membership allows a different polynomial or score at each order.

One direction applies the [diagonal ideal argument](../Rati/Condensation/PermanentScores.lean) directly to the signed equations. For the other, temporarily supply each input letter with an independent uniform choice among $N$ possibilities. This larger source has a repeatable bit, so [its repeatable probabilities generate the required ring](CONDENSATION_SAMPLING.md#what-the-attainable-bits-determine). A signed score of mean $q$ on $n$ letters therefore exists at the requested order. [Summing over the auxiliary choices](../Rati/Condensation/AverageUniform.lean) gives a score on the original source of mean $N^n q$. Do this for $N=2$ and $N=3$, allowing different lengths. Bézout combines the two scores to recover $q$ exactly.

This argument uses negative scores essentially. For actual events see the [sign obstruction](CONDENSATION_SAMPLING.md#why-the-signs-matter) and the [test for a positive fraction](CONDENSATION_FRACTION.md). The [public Lean examples](../examples/Condensation.lean) exercise the polynomial criterion, the intersection formula and the dense hierarchy.

## What changes between finite orders

Put $B=A\cap\overline{\mathbb Q}$ and $K_\sigma=\mathbb Q(B)$. Here the bar denotes the algebraic numbers. Both $K_\sigma$ and the permanent field $L_\sigma$ are number fields, even if some $s_i$ are transcendental. For $K_\sigma$ this follows by [embedding the field](../Rati/Condensation/AlgebraicWeights.lean) into the finitely generated rational algebra $\mathbb Q[s_i]$. Inversion of a nonzero algebraic element stays inside that algebra.

For **every finite $r\ge1$**,

$$
M_r B \subseteq A_r \subseteq B,\qquad
\mathbb Q(A_r)=K_\sigma,\qquad
[B:A_r]_{\rm add}\ \le\ M_r^{[K_\sigma:\mathbb Q]},
$$

for some positive integer $M_r$ independent of the requested probability. The last quantity bounds the number of additive classes. The additive group of $B$ itself can have unbounded denominators.

1. [Substitute polynomials](../Rati/Condensation/ContactSubstitution.lean) to see that $A_r$ depends only on $A$. Given an algebraic $x\in A$, the one-variable construction flattens some positive integer multiple of $x$ to order $r$. Composing it with any expression for $x$ gives a multivariate representative.
2. To get [one multiplier for every $x$](../Rati/Condensation/SignedConductor.lean), work modulo $I_s^{r+1}$. Each $s_i$ differs from the image of $X_i$ by a nilpotent. Adjoining the constants $s_i$ to the integer polynomial image therefore gives a finite module over a Noetherian ring. The submodules of elements sent back into that ring by some fixed positive integer have a [largest member](../Rati/Condensation/UniformInteger.lean). Multiplying two integers combines the requirements.
3. For any finite collection of distinct classes, take the additive group generated by representatives. Its integer basis has at most $[K_\sigma:\mathbb Q]$ members. The [basis coordinates modulo $M_r$](../Rati/Condensation/FiniteResidues.lean) distinguish the representatives. This proves the [index bound](../Rati/Condensation/SignedIndex.lean).

The intersection can have a smaller fraction field. Taking the intersection and forming the fraction field need not commute.

## From a pair to the entire sequence

Assume mixing. Let $T$ be the [visible embeddings](../Rati/Condensation/VisibleFields.lean) of $K_\sigma$. These agree on $B$ with a real specialization of $A$ taking every weight to a nonnegative number. Put

$$
U=\{x\in B:0<\iota(x)<1\text{ for all }\iota\in T\}.
$$

At order $r+1\ge2$ the [possible nonconstant bit biases](../Rati/Condensation/FiniteBits.lean) are exactly $S_r=U\cap A_r$. The following cases exhaust the possibilities.

| Source test | Operational consequence |
|---|---|
| $U=\varnothing$ | No nonconstant tag works on a pair. |
| $U\ne\varnothing$ and $K_\sigma=L_\sigma$ | Every channel that works on a pair works on a positive fraction of the word. |
| $U\ne\varnothing$ and $K_\sigma\ne L_\sigma$ | Changing the binary tag yields arbitrarily high finite cutoffs on the same source. |

In the last case, each **fixed** tag still has a last successful order or works for a positive fraction. See the [field comparison](../Rati/Condensation/HighCutoffs.lean), the [general channel theorem](../Rati/Condensation/ChannelCutoff.lean) and the [fraction theorem](CONDENSATION_FRACTION.md). If all the weights are algebraic and there are at least two letters, any letter probability belongs to $U$. The last case is then equivalent to [failure to copy the source on one pair](../Rati/Condensation/CopyCutoffs.lean).

A positive cutoff $k$ means success through $k$ on all sufficiently long words and failure at $k+1$ on **every** positive length. [One channel entry](../Rati/Condensation/ChannelCutoff.lean), used as a binary tag bias, always witnesses the same cutoff. Cutoff one is possible exactly when copying on a pair fails. For $r\ge1$ the test for $k=r+1$ is $U\ne\varnothing$ and $A_{r+1}\subsetneq A_r$. If even one such cutoff occurs, there must be arbitrarily high ones. Otherwise the rings eventually stabilize, and the [intersection formula](#what-survives-every-order) forces $K_\sigma=L_\sigma$. The result allows gaps.

## Why the exact cutoff is dense

If $U$ is nonempty, then for every finite $r\ge1$ the set $S_r$ [recovers the whole ring $A_r$, the field $K_\sigma$ and the visible embeddings](../Rati/Condensation/OrderApproximation.lean). This is the same [splitting argument](../Rati/Condensation/InteriorValues.lean) used for repeatable probabilities. A stronger approximation statement holds here. **Every additive class** of $B$ modulo $A_r$ is simultaneously dense at $T$. Indeed $B$ is dense by [interpolation](../Rati/Condensation/InteriorApproximation.lean) using a point of $U$. Scaling by $M_r$ and translating by a representative preserve density.

To obtain cutoff $r+1$, take $x\in A_r\setminus A_{r+1}$. The entire class $x+A_{r+1}$ stays inside that difference. [Choose its images](../Rati/Condensation/DenseCutoff.lean) independently inside any prescribed open intervals in $(0,1)$. The resulting tag works through $r+1$ and fails at $r+2$. This proof works also for algebraic witnesses at cutoff one.

For a transcendental first-order witness, [powers and complementation](../Rati/Condensation/BiasPowers.lean) preserve transcendence and the ordinary draw. The values $(1-q^j)^m$ move down from one in steps of at most $q^j$, so they meet any requested open interval. They cannot pass a pair. This completes [density at every attainable positive cutoff](../Rati/Condensation/BiasCutoff.lean) under the mixing assumption. The powers argument for density of biases that **pass** a fixed order works on every finite source as soon as one nonconstant bit passes it.

These are existence results. The proofs give no general algorithm for computing the multiplier, the full set of strict decreases or the shortest working word from arbitrary real data.
