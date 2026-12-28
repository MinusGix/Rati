# How many inspections can one probability survive?

A shared letter has a finite alphabet $E$ with probabilities $s_i>0$. Write $A=\mathbb Z[s_i:i\in E]$. Given a real number $q$, can we find a finite word of independent letters and an **integer score** with conditional mean $q$ after seeing any $r$ of its positions? The score may be negative. An event is the special case where all scores are zero or one.

Call the set of such means $A_r$. The offset matters. An additional label inspected at one position must hide from the other $r$ letters in an inspection of **$k=r+1$** positions. The [row reduction](CONDENSATION_ROWS.md#a-common-reduction-for-all-finite-channels) makes this precise.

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

This argument uses negative scores essentially. For actual events see the [sign obstruction](CONDENSATION_SAMPLING.md#why-the-signs-matter) and the [test for a positive fraction](CONDENSATION_FRACTION.md). The [public Lean examples](../examples/Condensation.lean) exercise both the polynomial criterion and the intersection formula.
