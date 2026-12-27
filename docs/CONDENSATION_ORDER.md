# How large can an exact view be?

Suppose an observer can use the **entire** public message to bet on any chosen set of pairs. A near-optimal message can hide every set of a thousand pairs at once. Can it hide every set comprising one per cent of a long word?

**No.** In fact, for any positive fraction, some set that small must contain a dependence between pairs after conditioning on the message. This is true even if we allow the message to tell us something different about each individual pair.

[The general proof](CONDENSATION_CUTOFF.md) now gives this obstruction for every finite source without perfect condensation. This page specializes to noisy parity and follows the more quantitative bounds available there.

## The sharp cutoff

Write $Z_i=(X_i,Y_i)$ for independent copies of two fair bits which disagree with probability $0<p<1/2$. Let $R=R(p)$ be the [limiting excess per pair](CONDENSATION_BLOCKS.md#the-binary-formula). Use nats throughout.

Choose a fixed finite channel $K$ from pairs to labels and any sequence $1\le k(n)\le n$ eventually. The following conditions are equivalent.

* For every $\varepsilon>0$, at every sufficiently large $n$, one message of excess at most $n(R+\varepsilon)$ realizes [exact product views](CONDENSATION_EXACT.md#the-quantifiers) of $K$ on **all** tuples through size $k(n)$.
* $K$ is a randomized readout of the [distinguished bit](CONDENSATION_EXPERIMENTS.md#the-parity-result) and $k(n)/n\to0$.

[`exact_order_iff` and `exact_masks_order_iff`](../Rati/Condensation/ParityOrder.lean) prove this with or without arbitrary independent private masks, whose laws and sizes can change with $n$. The channel is fixed here. The obstruction to a positive fraction is uniform even over varying channels and alphabets.

For $K$ equivalent to the bit there is a [matching finite price bound](CONDENSATION_SINGLE.md). The extra cost per pair has order $(1+\log n)/n$ for $k=1$ and [order $\sqrt{k/n}$](CONDENSATION_ROOT.md) for $2\le k\le n$. For every strict readout of the bit, including silence, [the matching finite bounds](CONDENSATION_OVERLAP.md) give order $(k/n)\log(en/k)$ for the extra price per pair. The [converse](CONDENSATION_HIDDEN.md) also applies to any experiment with different decision sets. For a target the bit cannot simulate the sharper lower bound is linear in $n$ in total, even for $k=1$. See [the full table and the quantitative comparison](CONDENSATION_PRICES.md).

Three useful special cases clarify the quantifiers.

* **Silence.** When $K$ is constant, the law of the message is identical under every assignment of values to any selected tuple. The [silence theorem](../Rati/Condensation/ParityOrderSilence.lean) gives the same cutoff with no auxiliary labels or decoder.
* **Independence.** Drop $K$ entirely. Require just that the selected pairs be independent given the message. [`independence_order_iff`](../Rati/Condensation/ParityOrder.lean) still gives exactly the sublinear sequences.
* **A fixed price allowance.** For each $\varepsilon>0$, the [construction](CONDENSATION_EXACT.md#the-price-of-inspecting-a-fraction) reaches a positive fraction depending on that allowance. For each fixed fraction $\tau>0$, [`rigidity`](../Rati/Condensation/ParityOrderPrice.lean) requires an allowance of at least some $\eta(p,\tau)>0$ whenever $2\le k\le n$ and $k\ge\tau n$.

The lower bounds concern exact equalities. They do not give the cutoff for small nonzero simulation error. The selected positions are fixed before seeing the message. The decoder works simultaneously on the whole word, and the reverse simulator may depend on the positions.

## One entropy test per tuple

Fix a tuple $J$. Suppose $Y_J'$ is decoded from the message $S$ and already has the requested channel $K^{\otimes |J|}$ from $Z_J$. Then

$$
S\ \text{can be simulated from }Y_J'\ \text{in every state}
\quad\Longleftrightarrow\quad
H(Z_J\mid S)=H(Z_J\mid Y_J').
$$

[`exact_iff_entropy`](../Rati/Condensation/ExactEntropy.lean) is a direct test for the reverse requirement. Comparability matters here. In general, [two experiments have the same decision sets](../Rati/Condensation/DecisionPosterior.lean) exactly when their **random posteriors have the same distribution** under one full-support prior. For a garbling, equality of conditional entropy already forces this distributional equality.

The entropy of the product experiment is additive. Applied to each tuple and its singleton positions, this shows that the pairs are [independent given the message](../Rati/Condensation/ExactIndependence.lean) on every set of at most $k$ positions. This step also works if only equality of decision sets is specified.

## What a named position costs

Write $\mu$ for the four-state prior and $P_b$ for the posterior at the distinguished bit $b$. It puts $1-3p/2$ on $(b,b)$ and $p/2$ on every other state. Put

$$
I=\log 2-h(p),\qquad M=I+R,\qquad
w=\frac{\log(2(1-p)/p-1)}{2\log((1-p)/p)}\in(1/2,1).
$$

For an experiment $K$, take expectations over its random posterior $Q$ under $\mu$. Define

$$
m=\mathbb E D(Q\Vert\mu),\qquad
\ell=\mathbb E\log\max_z\frac{Q(z)}{\mu(z)}.
$$

The one-letter support defect $d(K)$ is the expectation of

$$
d(Q)=w\bigl[H(Q_X)+H(Q_Y)\bigr]+\mathbb E_Q[\text{penalty}]-H(Q),
$$

with the [same penalty](../Rati/Condensation/ParityBlockSupport.lean) as in the limiting price proof. Equivalently, since $\mathbb E Q=\mu$, replace the averaged penalty by $2(1-w)h(p)-R$. The defect is nonnegative and it vanishes exactly when $K$ and the bit have identical decision sets.

Let $\Delta$ be the total excess above $nR$. [`finite_bounds`](../Rati/Condensation/ParityOrderChannel.lean) gives two simultaneous bounds for every $1\le k\le n$.

$$
\begin{aligned}
\Delta &\ge k\,d(K),\\
2w\Delta &\ge k\,d(K)+(2w-1)\big[n(m-M)+(k-1)(\ell-m)\big].
\end{aligned}
$$

In particular,

* [silence](../Rati/Condensation/ParityOrderSilence.lean) requires $\Delta\ge k[(2w-1)I-R]$ with strictly positive coefficient,
* [the distinguished bit](../Rati/Condensation/ParityOrderSlope.lean) has $m=M$ and $\ell=\log((2-3p)/(1-p))>M$, giving $\Delta\ge (k-1)(2w-1)(\ell-M)/(2w)$.

The second bound picks up the case where the first vanishes. For the bit a [quadratic test](CONDENSATION_ROOT.md#a-test-for-how-rare-a-message-must-be) strengthens the dependence on $k$ from $k-1$ to a constant times $\sqrt{nk}$ for $k\ge2$. These are lower bounds on the price at a specified length. The exact minimum surcharge at each length is a separate question.

## Why the converse works

Fix a realized message $s$. Write $Q_i$ for the resulting posterior of pair $i$. Pick any $k-1$ positions. At each position choose a state maximizing $Q_i(z)/\mu(z)$. All these choices can occur together. Conditioning on them leaves the posterior at every remaining position unchanged, since adding any one position uses at most $k$ pairs.

The [surprise of the message](../Rati/Condensation/PosteriorSelection.lean), $-\log\Pr(S=s)$, must therefore pay the **largest** log likelihood ratio at each chosen position and the **mean** log likelihood ratio elsewhere. Averaging gives $H(S)\ge nm+(k-1)(\ell-m)$ for a prescribed channel. The [supporting inequality](../Rati/Condensation/ParityOrderSupport.lean) bounds the entropy available for these charges and the [defect on any subset](../Rati/Condensation/ParityOrderSubset.lean).

For varying channels, a small defect on all sets of size $k$ bounds the sum of one-position defects by [averaging cyclic translates](../Rati/Condensation/SubsetAverage.lean). If $k/n$ stays positive and $\Delta/n$ tends to zero, the mean defect must tend to zero. A [compactness argument on four probabilities](../Rati/Condensation/ParityOrderCompact.lean) then forces the average information toward at least $M$ and the peak information strictly above $M$. This contradicts the entropy bound. The argument needs no compactness assumption on message spaces.

## Checking the statements

Run `lake build Rati.Condensation.ParityOrderSilence examples.CondensationAudit`. The [examples](../examples/Condensation.lean) include both the silence equivalence and the simultaneous size and channel criterion with changing private tapes.
