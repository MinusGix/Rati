# The price of inspecting two positions

One observer will name two positions in a long record and bet on the four bits there. They may use the entire shared message. How expensive is it to give them exactly two independent copies of the best single-position experiment?

**An extra order of $\sqrt n$ nats in total.** The price per pair still tends to the optimum. Asking for all triples leaves that order unchanged. Asking for all sets of up to $\sqrt n$ positions raises it to $n^{3/4}$.

The [one-position price](CONDENSATION_SINGLE.md) is lower. Exactness separately at every named pair costs order $1+\log n$ in total. The [combined theorem](../Rati/Condensation/ParityFinitePrice.lean) covers every positive length and inspection size.

For [any finite two-reader source](CONDENSATION_ROOT_GENERAL.md), a square-root upper bound holds at every target’s own minimum price. On imperfect sources a matching lower bound holds for minimizing forecasts starting at triples.

## The finite theorem

Use $n$ independent copies of the fair bit pair with disagreement probability $0<p<1/2$. Let $R$ be the [limiting price per pair](CONDENSATION_BLOCKS.md#the-binary-formula) in nats. Given the distinguished bit $B=b$, the posterior $P_b$ puts $a=1-3p/2$ on $(b,b)$, and $p/2$ on each of the other three states. The prior $\mu$ is the average of the two posteriors.

An [exact view](CONDENSATION_EXACT.md#the-quantifiers) specifies one decoder for the whole message $S$. For every tuple of at most $k$ distinct positions, the selected labels must have the requested product channel $K^{\otimes j}$ given those $j$ states. They must also suffice to simulate **all of $S$** about the selected states, in each state. This last condition prevents the rest of the message from helping with the bet.

Let $\Delta$ be the excess of the encoding above $nR$. For any fixed finite $K$ with the same decision sets as $B$, there exist $0<c_p,C_{p,K}<\infty$ such that for **every** $2\le k\le n$,

$$
\begin{aligned}
\text{every exact encoding has}\quad &\Delta\ge c_p\sqrt{nk},\\
\text{some exact encoding has}\quad &\Delta\le C_{p,K}\sqrt{nk}.
\end{aligned}
$$

[`exact_root` and `exact_masks_root`](../Rati/Condensation/ParityRoot.lean) give the two bounds simultaneously. The **same constants** work for every pair of finite independent private masks, with arbitrary sizes and biases. Both the source and observation requirements are exact at finite length. The constants need not be optimal.

The upper bound holds more widely, for every randomized readout of $B$ and $1\le k\le n$. The lower bound here needs equivalence to $B$. The [sharper price for every fixed strict readout](CONDENSATION_OVERLAP.md), including silence, has order $k\log(en/k)$ in total. Requiring only an approximate view or selecting positions after seeing the message changes the problem.

## A test for how rare a message must be

For a realized message $s$, write $\alpha=\Pr(S=s)$, $Q=\Pr(Z^n\in\cdot\mid S=s)$, and $P$ for the product of its one-position marginals. Each factor of $P$ is one of the two $P_b$ by [equality of decision sets](../Rati/Condensation/DecisionPosterior.lean). The [conditional independence implication](../Rati/Condensation/ExactIndependence.lean) says that $Q$ and $P$ agree on every sum of functions each involving at most $k$ positions. Call such a sum a test of degree at most $k$.

Set $L=\log(P/\mu^{\otimes n})$ and $M=D(P_b\Vert\mu)=\log 2-h(p)+R$. We know $\alpha Q\le\mu^{\otimes n}$ pointwise. For every **nonnegative** test $u$ of degree at most $k$,

$$
\mathbb E_Q[u L]\le -\log\alpha\,\mathbb E_Q[u].
$$

Indeed, on the support of $Q$, $L+\log\alpha\le\log(P/Q)\le P/Q-1$. The remaining sum is at most $\mathbb E_Pu-\mathbb E_Qu=0$. This [weighted inequality](../Rati/Condensation/MomentCharge.lean) is useful in two ways.

### At least three positions

Since $L$ is a sum of one-letter scores, a degree $k-1$ test lets us compute both expectations under $P$. A test of mean one that favors high $L$ makes the message rarer.

Divide the positions into $\lfloor(k-1)/2\rfloor$ groups of size at most $8n/k$. Put $v_i=\sqrt{k/(8n)}(\mathbf 1_{\text{favored state at }i}-a)$. On a group $A$ take the [quadratic](../Rati/Condensation/QuadraticTest.lean)

$$
u_A=\frac{(1+\sum_{i\in A}v_i)^2+1-\sum_{i\in A}v_i^2}{2}.
$$

The sum of squares is at most one. Under $P$, each $u_A$ has mean one. The product over groups has degree at most $k-1$ and shifts the mean of each letter score by its covariance with $v_i$. Writing $\ell=\log((2-3p)/(1-p))>M$, [`bit_surprise`](../Rati/Condensation/ParityOrderRoot.lean) gives

$$
-\log\alpha\ \ge\ nM+\sqrt{nk/8}\,a(\ell-M).
$$

This holds for **each** realized message. Averaging gives the entropy bound.

### Why two positions suffice

A quadratic times $L$ can involve three letters. We still have the weighted inequality under $Q$. The key is a statistic which works for both posteriors and the source. Count disagreements, with the sign reversed and the mean removed,

$$
T=\sum_i(p-\mathbf 1_{X_i\ne Y_i}),\qquad W=L-nM.
$$

The bit changes which agreement is likely. It leaves the disagreement probability equal to $p$, and the log likelihood ratio on a disagreement is zero. Pairwise agreement of $Q$ and $P$ now gives

$$
\mathbb E_Q T=\mathbb E_Q W=0,\quad
\mathbb E_Q T^2=nV,\quad
\mathbb E_Q W^2\le nZ,\quad
\mathbb E_Q TW=npM,
$$

where $V=p(1-p)$ and $Z$ bounds the variance of either letter score. Use $u=(A\sqrt n+T)^2$. The cross term contributes $2A n^{3/2} pM$. The unknown cubic term satisfies $2\sqrt n\, T^2W\ge -nW^2-T^4$.

Here it matters that $T$ is **the same function of the states for every message**. Averaging over messages restores the original independent source for $T^4$, with $\mathbb E T^4\le n^2((4+2/p)V)^2$. Taking $A=(Z+((4+2/p)V)^2+1)/(4pM)$ yields

$$
H(S)\ge nM+\frac{\sqrt n}{2(A^2+V)}.
$$

The [general argument](../Rati/Condensation/PairEntropy.lean) needs only a common centered score with fixed variance and positive covariance with the information density. [`counts`](../Rati/Condensation/ParityOrderPair.lean) supplies it here. In both cases the [supporting inequality](../Rati/Condensation/ParityOrderSupport.lean) gives $2w\Delta\ge(2w-1)(H(S)-nM)$ for the [same $w>1/2$](CONDENSATION_ORDER.md#what-a-named-position-costs) as before.

## Building a matching message

The construction applies to **any** finite mixture of positive laws $P_b$ with the same $D(P_b\Vert\mu)=M$ and mean law $\mu$, followed by any finite randomized readout. Its baseline price is the price of that mixture. [`Mixture.root_code`](../Rati/Condensation/RootCode.lean) gives the finite bound.

Two changes to the [single reserve construction](CONDENSATION_EXACT.md#why-exact-correction-works) remove a logarithmic loss.

1. **Control all local tests together.** If every letter probability is at least $1/C$, a degree $k$ test $f$ under a product law satisfies
   $$
   \|f\|_4^2\le (4+C)^k\|f\|_2^2,\qquad
   \|f\|_2\le (4+C)^k\|f\|_1.
   $$
   [`Degree.fourth` and `Degree.second`](../Rati/Condensation/ProductMoments.lean) follow by centering one coordinate at a time and interpolating. By Cauchy–Schwarz, a set of probability at most $(\eta/(4+C)^k)^2$ carries at most a fraction $\eta$ of the absolute integral of **any** such test. This bound is independent of the ambient length.

2. **Reuse half of each remainder.** For each hidden word, keep a density $a_h$ over its ideal product posterior with all tested moments unchanged. Start at $U=1$, $a_h=1$. Maintain
   $$
   1/2+1/(2U)\le a_h\le U.
   $$
   [Finite separation](../Rati/Condensation/LayerBalance.lean) with $\eta=1/(16U^2)$ gives another normalized density $b_h$ with the same moments, $0\le b_h\le a_h+1/(8U)$, vanishing on the high likelihood tail. The [log likelihood cutoff](../Rati/Condensation/LayerLevel.lean) is $nM+O((1+\log U)\sqrt{nk})$. Sample short tables for this portion. The [correction](../Rati/Condensation/LayerCorrect.lean) lifts the sampling error to functions $d_h$ with zero tested moments and $|d_h|\le1/(8U)$. Use the sampled tables half the time. For the remaining half, use $2a_h-b_h+d_h$, which satisfies the same bounds with $4U$ in place of $U$.

At stage $j$, $U=4^j$ and the probability of reaching that stage is $2^{-j}$. The [mean cost](../Rati/Condensation/LayerSum.lean) stays bounded by $nM+O(\sqrt{nk})$, including the branch labels. The recursion terminates at finite depth using the full remaining table. List costs of order $k(1+\log(n/k))$ fit in the same bound. For $2k>n$ the full table alone suffices. [`rootFee`](../Rati/Condensation/RootFee.lean) gives a concrete constant.

This is an existence result for finite randomized encoders. The full tables can be very large.

## Checking the result

Run `lake build Rati.Condensation.ParityRoot examples.CondensationAudit`. The [worked example](../examples/Condensation.lean) places both private laws inside the quantifiers for the two constants.
