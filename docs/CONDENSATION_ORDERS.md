# Every finite cutoff on the same shared bit

Take a biased bit with $p=2^{-1/3}$. Two readers see the same word of independent bits. They must produce one deterministic public output, with the original bit and an extra bit at each position. On any inspected positions, the extra bits must look independent of the originals and one another, with the requested bias. The entire message must also satisfy the [simulation condition](CONDENSATION_ROWS.md).

Pick any positive integer $k$. Request the extra bias

$$
\boxed{\quad q_k=\big\{3^{k-1}(k-1)!\,p\big\} \quad}
$$

where braces denote the fractional part. **This gives exactly $k$ free inspections.** All sufficiently long words work through order $k$. No positive length works at order $k+1$. The first three biases are $p$, $3p-2$ and $18p-14$. With the very same source, a fair extra bit works for a positive fraction of the word.

[`cube_hierarchy` and `radical_cutoff`](../Rati/Condensation/RadicalCutoff.lean) prove the formula with $3$ replaced by **any** $d>0$ that is not a power of two and $p=2^{-1/d}$. If $d$ is a power of two the bit [can copy itself](CONDENSATION_BITS.md), so every label that works once works to every fixed order. These are zero-cost results. They differ from the [limiting price](CONDENSATION_LABELS.md), which allows a vanishing cost per position.

**Every one of these cutoffs occurs densely.** Choose any open interval inside $(0,1)$, as small as desired. Then choose any $k\ge1$. There is a tag bias in that interval with exact cutoff $k$. [`cube_dense` and `radical_dense`](../Rati/Condensation/DenseHierarchy.lean) prove this for the cubic source and the full noncopyable radical family. The displayed formula gives one explicit witness per cutoff. The [additive classes](CONDENSATION_JETS.md#why-the-exact-cutoff-is-dense) explain how to find witnesses near arbitrary biases.

## Two tests for a general channel

Use the [common-part hypotheses](CONDENSATION_ROWS.md#a-common-reduction-for-all-finite-channels). Both reports determine a common bit $J$, and $H(J)$ accounts for their mutual information. Its bias is $p\in(0,1)$. The requested finite channel $K$ may have arbitrary real entries and different rows. In each test require `directPrice` to be zero. This says a label reveals $J$ and its law depends only on $J$. The arithmetic checks below apply to each nonzero row entry $q$ separately.

The [finite-alphabet sampling theorem](CONDENSATION_SAMPLING.md) explains why the entries can be tested separately, even when the common letter has more than two values. [Multivariate Taylor coefficients](CONDENSATION_JETS.md) give the finite-alphabet test. For a bit it reduces to divisibility of a single derivative.

### A given order

Let $Q$ be a primitive irreducible integer polynomial for $p$ with $|Q(0)|=|Q(1)|=1$. A positive order $k$ is feasible at some positive length exactly when every entry passes this test.

$$
\begin{gathered}
F\in\mathbb Z[X],\qquad F(p)=q,\qquad Q^{k-1}\mid F',\\
F(t)>0\quad\text{for every real root }0<t<1\text{ of }Q.
\end{gathered}
$$

See [`bit_order_iff`](../Rati/Condensation/BitOrderRows.lean) and [`OrderValue`](../Rati/Condensation/BitOrderValue.lean). The same order then works at every sufficiently large length. The polynomial can have negative coefficients and can take values outside $[0,1]$ elsewhere. Only the signs at the interior roots matter. At $k=1$ this recovers ordinary sampling. At $k=2$ the condition is the [stationary representative test](../Rati/Condensation/BitSlope.lean).

There is a [one-step test](../Rati/Condensation/BitRaise.lean) for increasing $k$. Given $F'=Q^{k-1}G$, ask whether
$$
 G(p)\in kQ'(p)\,\mathbb Z[p].
$$
Indeed every other representative that already works through order $k$ differs by $Q^k T$. Subtracting this correction changes $G$ by $kQ'T$ modulo $Q$. This explains why checking only whether $F'(p)=0$ eventually loses information.

### All fixed orders together

[`bit_channel_orders_iff`](../Rati/Condensation/BitRepeatRows.lean) works for **every bias**, including transcendental ones.

* Deterministic rows already work on the full word when the direct price is zero.
* For a channel with a nondeterministic row, require an algebraic bias and the two unit endpoints above. Each entry must pass the one-position test. For any representative $H$ of $q$ require the following additional condition, including at nonreal conjugates.

$$
\boxed{\quad Q(t)=0,\quad (p-t)^{-1}\notin\mathbb Z[p,t]
           \quad\Longrightarrow\quad H(t)=q .\quad}
$$

The inverse condition means there is no $u$ in the indicated ring with $(p-t)u=1$. Equivalently, $p$ and $t$ [coincide modulo some maximal ideal](../Rati/Condensation/BitJointRing.lean) of that ring. At $t=p$ the equality is automatic. Every choice of $H$ agrees on all these roots.

The [conjugate test](../Rati/Condensation/BitConjugates.lean) defines one [intermediate field](../Rati/Condensation/BitField.lean) $L_p\subseteq\mathbb Q(p)$. An element of $\mathbb Q(p)$ lies in $L_p$ when every embedding sending $p$ to one of the specified conjugates fixes the element. With unit endpoints the rule becomes

$$
\text{all fixed orders}\ \iff\
\text{one position works and all entries belong to }L_p.
$$

For **every** bias, [`bit_fraction_iff` and `bit_fraction_field_iff`](../Rati/Condensation/BitFraction.lean) give exactly the same tests for a **fixed positive fraction**. The [proof](CONDENSATION_CONSENSUS.md) also gives optimal seed length up to constant factors.

* $L_p=\mathbb Q(p)$ [exactly when](../Rati/Condensation/BitFieldTest.lean) $Q$ and $Q'$ are coprime in $\mathbb Z[X]$. This recovers the self-copy test.
* If the degree is prime and the coprimality test fails, $L_p=\mathbb Q$. [`prime_orders_iff` and `prime_fraction_iff`](../Rati/Condensation/BitFieldRows.lean) reduce this case to the [denominator test](CONDENSATION_ROWS.md#rational-labels-at-any-bias).
* With composite degree there may be a genuine intermediate field. At $p=2^{-1/6}$ the surviving entries are exactly the probabilities in $\mathbb Z[1/\sqrt2]$. An AND of three inputs exposes the repeatable bias $p^3$.
* Whenever the endpoints pass and coprimality fails, binary tags have [arbitrarily large finite cutoffs](../Rati/Condensation/BitCutoffs.lean) on that source. This last result allows gaps between cutoffs. The radical formula above proves that there are no gaps in its own family.

## Why the cutoff formula is exact

Put $Q=1-2X^d$. Use $S_0=X$ and $a_0=1$. Define
$$
\begin{aligned}
S_{r+1}&=d(r+1)S_r+a_r XQ^{r+1},\\
a_{r+1}&=(1+d(r+1))a_r .
\end{aligned}
$$
Since $XQ'=d(Q-1)$, direct differentiation gives $S_r'=a_rQ^r$. At the positive root, $S_r(p)=d^r r!\,p$. Subtract its integer part to get the required representative. Its complement $1-F$ works as well. The sign test is immediate because there is only one interior root.

Why must it stop there? Every $a_r$ is one modulo $d$. An additional derivative would force $a_r$ to be a multiple of $d$ in $\mathbb Z[p]$, since $Q'$ has a factor $d$. Hence $d$ would be invertible there. [Exactly the powers of two](../Rati/Condensation/BitRadicalTest.lean) are invertible among the positive integers. This also proves that the proposed fractional part cannot be zero, since zero has representatives of every order. See [`step_polynomial` and `step_obstruction`](../Rati/Condensation/RadicalSteps.lean).

## How the finite-order test becomes a deterministic rule

Fix one channel row. [The reduction to rows](../Rati/Condensation/RowOrder.lean) asks for a draw independent of any $r=k-1$ inputs. The [necessary condition](../Rati/Condensation/BitHigher.lean) is contact of order $k$ at $p$, meaning $(X-p)^k\mid F(X)-q$ over the reals. It is equivalent to the integer derivative test. The converse has to turn the zeros of a polynomial into simultaneous independence from *each particular set* of inputs.

1. **Prepare the counts.** [Interpolate](../Rati/Condensation/BitOrderValue.lean) all labels at once, preserving the contact and making their total identically one. For each nonzero label, every mixed Hamming layer at large enough length has a [positive count](../Rati/Condensation/BitInterior.lean). The all-zero and all-one words can each have only one label.
2. **Make signed integer counts on individual words.** If the remaining polynomial has degree at most $m$, take a fresh block of $m$ bits $w_i$. Subtract its degree-$m$ coefficient times $\prod_i(X-w_i)$. This lowers the degree without any division. Repeat until the result is an integer. [Expanding around $p$](../Rati/Condensation/BitExpand.lean) shows why this works. A product of $s$ centered fresh bits costs a test $s$ positions to see, and the remaining shifted power accounts for the rest. The resulting [signed counts](../Rati/Condensation/BitOrthogonal.lean) have the required conditional means and [correct totals in each layer](../Rati/Condensation/BitWeigh.lean).
3. **Remove negative counts.** Sum over every permutation of the input positions. Each count becomes constant on a layer. Take enough full sums that adding one original signed copy still leaves all counts nonnegative. Interior positivity handles the mixed layers and the constant words are singletons. We now have [two tables](../Rati/Condensation/BitBlend.lean), with row sums $N$ and $N+1$. Within each layer, [Hall's theorem](../Rati/Condensation/MatchCounts.lean) splits them into that many deterministic labelings. Each labeling individually has the right probabilities. The sum of their errors is invisible to $r$ inputs.
4. **Choose a labeling without external randomness.** Use two groups of $N$ and $N+1$ choices, with equal weights within each group. One need only solve $Na+(N+1)b=1$. The [two weights](../Rati/Condensation/BitGroupWeights.lean) can have $r-1$ vanishing derivatives and be positive at every interior root. The construction uses a [common integer multiple](../Rati/Condensation/BitScale.lean) and a finite geometric sum. By induction a disjoint block can draw this selector independently of any $r-1$ positions. If all $r$ inspected inputs belong to the selector block, each chosen labeling already has the right law. Otherwise the selector retains its distribution and the group cancellations apply. This is the [induction step](../Rati/Condensation/BalancedFamily.lean).

Together these give [`order_draw_iff`](../Rati/Condensation/BitOrderDraw.lean), including zeros and arbitrary finite label alphabets. The proof can work even when **no nontrivial finite uniform draw** exists.

## Why all orders collapse to one identity

Write $A=\mathbb Z[p]$. The following is equivalent to all the derivative tests on a given $H(p)$.

$$
\exists W\in A[X],\quad W(p)=1,\quad
Q(X)\mid W(X)\big(H(X)-H(p)\big).
$$

For necessity, work modulo $Q$ in $A[X]$. Representatives of the same entry agree modulo $Q$. Arbitrarily high contact puts $H(X)-H(p)$ in every power of the diagonal ideal $(X-p)$. [Krull intersection](../Rati/Condensation/BitIntersection.lean) supplies the single multiplier $W$.

For sufficiency suppose $F'=Q^r G$ and $F(p)=H(p)$. [Differentiate the identity](../Rati/Condensation/BitSlopeLift.lean) and use separability to cancel $Q'$ modulo $Q$. This cancellation is valid even when $Q'$ has no integral inverse. A [nonzero integer multiple](../Rati/Condensation/BitCancel.lean) suffices, since the constant term of $Q$ is a unit. After raising the power on the right to $Q^{r+1}$, one final differentiation at $p$ gives $G(p)\in(r+1)Q'(p)A$. Thus the next order always works. See [`diagonal_iff`](../Rati/Condensation/BitRepeatValue.lean).

Finally, a multiplier can vanish at a conjugate $t$ and still be one at $p$ exactly when $p-t$ is a unit of $\mathbb Z[p,t]$. Multiply these separating polynomials for all roots where the label value differs. The resulting product gives the required identity by [separability](../Rati/Condensation/BitCollision.lean) and [descent of divisibility](../Rati/Condensation/BitDescent.lean).

## Verified boundary

The [Lean examples](../examples/Condensation.lean) in `CondensationExamples.Words` check the cutoff formula, finite test and field criterion through the public import. The results are exact existence and impossibility theorems. The polynomial and field tests here are mathematical equivalences. They do not provide an executable number-field solver or an efficient block construction.

The proof that the finite-order derivative test suffices assumes unit endpoints. If an endpoint fails, the [endpoint bound](CONDENSATION_ROWS.md#the-endpoint-bound) limits the possible orders, and there may still be a finite sampling question. For all fixed orders together the classification covers every common bit. The remaining rate question for a shared bit is how large a fraction works. For instance, [the square-root bound](CONDENSATION_RATE.md#the-all-true-input) is only an upper bound.
