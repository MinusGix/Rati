# The price of a finite word

How quickly does the unrestricted optimum approach the [many-pair limit](CONDENSATION_BLOCKS.md)? Fix a disagreement probability $0<p<1/2$. Write $Z_i=(X_i,Y_i)$ for independent copies of a pair of fair bits with this noise, and $V_n$ for the minimum worst entropy excess of a lossless two-reader code. The shared message can have any finite alphabet and any conditional law. Put

$$
R=h(p)-(1-p)h\!\left(\frac{p}{2(1-p)}\right)-p\log 2 .
$$

For every $n\ge1$, in nats,

$$
\boxed{c_p(1+\log n)\ \le\ V_n-nR\ \le\ C_p(1+\log n)}
$$

with $0<c_p\le C_p<\infty$. The same constants work for arbitrary finite independent private masks, even if the alphabets and the laws change at every length. More generally they work when each report is refined in a way that preserves mutual information between the two reports.

[`block_length`, `masked_length` and `refined_length`](../Rati/Condensation/ParityLength.lean) give these bounds. They leave the optimal leading constant and the ordering of adjacent per-pair prices open.

## A public observation at no change of order

For a concrete upper bound use the [exact singleton construction](CONDENSATION_SINGLE.md#buying-exact-singletons-for-logarithmic-cost). At each named position the message gives exactly the distinguished bit experiment $B$. With a fixed finite randomized readout $K$ of $B$, the same order suffices for $K$ with an upper constant allowed to depend on $K$. This includes a message independent of each individual pair. [`singleton_price`](../Rati/Condensation/ParityLength.lean) combines the upper bound with the unrestricted converse.

The interesting part is the lower bound. In a general code even a perfect description of the single-position posteriors can miss all of the dependence carrying the price. The proof compares each message to a law constructed one letter at a time.

## The budget for a message

Let $\mu$ be the one-pair prior. Given $B=b$, write $P_b$ for the law putting $1-3p/2$ on $(b,b)$ and $p/2$ elsewhere. Set $u=(1-p)/p$ and $w=\log(2u-1)/(2\log u)\in(1/2,1)$. For any one-pair law $q$, set

$$
d(q)=D(q\Vert P_b)-w\big[D(q_X\Vert P_{b,X})+D(q_Y\Vert P_{b,Y})\big].
$$

This expression is [independent of the choice of $b$](../Rati/Condensation/ParityRigidityLocal.lean), nonnegative and [zero only at the two $P_b$](../Rati/Condensation/ParityOrderDefect.lean).

Write $\Delta$ for the code's excess above $nR$ and $S$ for its public message. At stage $i$ let $q_i$ be the posterior of $Z_i$ given $S$ and the preceding pairs. The [support budget](../Rati/Condensation/ParityRigidityCost.lean) and the [chain rule](../Rati/Condensation/ParityOrderSubset.lean) give

$$
(1-w)H(S\mid Z^n)+\sum_i\mathbb E\, d(q_i)\le\Delta .
$$

Conditioning on the full past can only reduce each reader's conditional entropy compared with seeing their own past. The term $H(S\mid Z^n)$ includes randomness from any masks. The [refinement inequality](../Rati/Condensation/BlockGap.lean) limits how much both private costs together can benefit from it.

## Why the two minima are stable

There is a constant $L_p<\infty$ with

$$
\min_b D(q\Vert P_b)\le L_p d(q)
$$

on the whole closed simplex. Near a zero, [a quadratic inequality](../Rati/Condensation/ParityRigidityQuadratic.lean) bounds the sum of the two marginal $\chi^2$ divergences by $(3-4p)/(2(1-p))$ times the joint one. The decisive fact is the [strict margin](../Rati/Condensation/ParityRigidityMargin.lean)

$$
w\,\frac{3-4p}{2(1-p)}<1.
$$

Equivalently $4u\log u-(3u-1)\log(2u-1)>0$. The function and its derivative vanish at $1$ and its second derivative is $4(u-1)^2/[u(2u-1)^2]$. Thus the margin absorbs the error in [replacing divergence by half the quadratic form](../Rati/Condensation/DivergenceQuadratic.lean) on a small neighborhood. [Compactness](../Rati/Condensation/ParityRigidityStability.lean) handles the rest, including zero cells.

## Turning the next pair

For each realized $s$ set $Q_s=\Pr(Z^n\in\cdot\mid S=s)$. Define $P_s$ sequentially by choosing at each prefix whichever $P_b$ is closer to the current $q_i$. This amounts to turning both bits of the next pair over whenever $b=1$, then using the same reference $P_0$ everywhere. The choice of turn depends only on the original prefix and $s$. So we can undo it in order, one letter at a time.

The resulting [permutation of the word space](../Rati/Condensation/DivergenceTree.lean) preserves $\mu^n$. Consequently the distribution of $\log(P_s/\mu^n)$ under $P_s$ is the same for every $s$, exactly that of a sum of independent scores under $P_0^n$. Meanwhile the [relative entropy chain rule](../Rati/Condensation/ParityRigidityTree.lean) gives

$$
\mathbb E_s D(Q_s\Vert P_s)\le L_p\sum_i\mathbb E\,d(q_i)\le L_p\Delta .
$$

## Why a logarithm remains

Let $\alpha_s=\Pr(S=s)$. The [small-interval estimate](../Rati/Condensation/PeakSum.lean) works at any shift. Applying it to both signs of the centered score gives the [uniform bound](../Rati/Condensation/DivergenceWindow.lean)

$$
\mathbb E_{P_s}\exp\!\left(-\left|\log\alpha_s+\log(P_s/\mu^n)\right|\right)
\le A_p/\sqrt n .
$$

Since $\alpha_s Q_s\le\mu^n$ pointwise, a [scalar logarithm inequality](../Rati/Condensation/DivergenceCap.lean) now gives

$$
\log(\sqrt n/A_p)+\log\alpha_s+D(Q_s\Vert\mu^n)
\le 2D(Q_s\Vert P_s)+2.
$$

Average over $s$. The middle two terms on the left sum to $-H(S\mid Z^n)$ in expectation. Thus

$$
\tfrac12\log n-\log A_p
\le H(S\mid Z^n)+2\mathbb E_s D(Q_s\Vert P_s)+2
\le \max\{1/(1-w),2L_p\}\,\Delta+2 .
$$

The [positive finite gap](../Rati/Condensation/ParityOrderLogGap.lean) covers the remaining short lengths. [`universal_log`](../Rati/Condensation/ParityRigidityCost.lean) applies to every message, including messages with no public decoder at all.
