# When does a label cost extra?

Two readers both see a fair bit. Ask the observer to see that bit and a fresh independent fair bit at each inspected position.

* For the **whole word** of length $n$, printing the extra bits costs $n\log 2$ nats.
* For **up to $\lfloor n/6\rfloor$ positions** the total cost is [exactly zero](CONDENSATION_ZERO.md). Every tuple through that size has exactly the right distribution. The observer's entire public message is simulable from the labels on any chosen tuple, as an experiment about the states on that tuple.
* If the shared bit and the new bit instead have the same rational nonuniform bias, the total cost is [positive and exponentially small](CONDENSATION_ZERO.md#turning-impossibility-into-a-price-bound) from pairs through some fixed positive fraction.
* If neither reader sees anything and the source is constant, asking for just the fresh bits costs at least $k(\log 2)/2$ nats for $k$ inspected positions, even with independent private masks.

The difference is whether the public message already has to carry information. In the first example the shared word supplies randomness outside the positions under inspection. The new labels need only look fresh on every selected tuple. They can depend on the rest of the word.

For rational input tables the [three outcomes are decidable in Lean](CONDENSATION_RATIONAL.md). The arithmetic of the common part determines whether the exponentially small price can be exactly zero.

## A complete test at the limiting price

Let $Z$ have a finite law on its positive support, $X,Y$ be the two reports, $J$ their [common part](CONDENSATION_CUTOFF.md) and $K$ the channel producing the requested finite signal $T$. The unconstrained limiting price is $R$. A [fixed fraction](../Rati/Condensation/PositiveOrder.lean) means that **one** $\delta>0$ works for **every** $\varepsilon>0$. For all sufficiently large $n$, a code of total price at most $n(R+\varepsilon)$ must work for all tuples through size $\lfloor\delta n\rfloor$.

This is possible exactly when all three conditions hold.

1. The reports are independent given $J$. Equivalently, $R=0$.
2. $T$ and $J$ simulate each other as experiments about $Z$. This permits splitting a component label into random sublabels that add no information about the state.
3. If $H(J)=0$, then $H(T)=0$.

The first two conditions together are exactly $P_Z(T)=0$, where $P_Z$ is the [direct price](CONDENSATION_CUTOFF.md#what-a-loss-of-information-costs). See [`direct_zero_iff`](../Rati/Condensation/CommonDecisions.lean). The last condition is important because every state-independent coin has the same decision value as silence.

The criterion holds unchanged with arbitrary independent private masks. More generally the refined reports may give extra information about the state, provided each reader retains the original report and the mutual information between their reports does not increase. See `fraction_iff`, `masked_fraction_iff` and `refined_fraction_iff` in [PositiveOrder](../Rati/Condensation/PositiveOrder.lean) and the [example](../examples/Condensation.lean) in `CondensationExamples.Words`.

**If the test passes**, some $\delta,c,A>0$ give a total cost at most $A e^{-cn}$ for all sufficiently large $n$ and all $k\le\delta n$. If it fails, [`fraction_gap`](../Rati/Condensation/FractionGap.lean) gives a positive excess per letter for every fixed lower bound on $k/n$, for $2\le k\le n$. These claims concern existence of a positive fraction. They do not determine the largest one.

## Why both directions of simulation matter

The [cutoff for imperfect sources](CONDENSATION_CUTOFF.md#the-order-of-inspection) already forces $R=0$. Then $I(X;Y)=H(J)$. For an exact code with message $S$ and total price $V$, [`common_bounds`](../Rati/Condensation/CommonBounds.lean) gives

$$
H(J^n\mid S)\le V,\qquad H(S\mid J^n)\le 2V.
$$

Both readers know $J^n$. Any uncertainty about it left by the message contributes to the joint cost. In the other direction, conditional independence given $J^n$ means the two private costs together cover any information in the message beyond the common word.

Inspecting $k$ letters gives three finite bounds.

$$
kH(J\mid T)\le V,\qquad
k\big(H(Z\mid J)-H(Z\mid T)\big)\le 2V,\qquad
kH(T)\le nH(J)+2V.
$$

The first forces $T$ to reveal $J$ when $V=o(n)$ and $k/n$ stays positive. The second then forces equality of the conditional state entropies, which [recovers reverse simulation](../Rati/Condensation/DecisionPosterior.lean). The third counts the printed labels, including any independent randomness.

## Changing the labels of an informative signal

There is a more general finite theorem. Start with **any** exact code realizing $K$ through order $k$. Suppose $I(Z;T)\ge\varepsilon>0$. For any decision-equivalent channel $L$ on a fixed finite output alphabet, [`equivalent_rate`](../Rati/Condensation/ExactRelabel.lean) supplies a code for $L$ at extra **total** cost at most

$$
A e^{-ck}\qquad (2\le k\le\delta n).
$$

The positive constants depend only on the prior, $\varepsilon$ and the new alphabet. The reports may even be arbitrary observations on an extension of the word. For two fixed channels one can use this theorem in each direction. Applying it to the common word at $k=\lfloor\delta n\rfloor$ proves the exponential upper bound above.

For fixed $k$, [`equivalent_price`](../Rati/Condensation/ExactRelabel.lean) gives finer control. Choose $0<b<I(Z;T)$, let $d$ be the new alphabet size and put $L_k=1+\binom{n}{k}d^k$. For any $1\le m\le\lfloor k/2\rfloor$ and $k\le n$ the additional total cost is at most

$$
L_k e^{-nb} + 2nb\left(\frac{Cm}{n}\right)^m.
$$

Here $C$ may depend on the prior and the information margin $I(Z;T)-b$. Taking $m=1$ gives a bounded cost for pairs and $m=2$ gives $O(1/n)$ for four positions. At $k=n$ the [full inspection formula](../Rati/Condensation/ExactFull.lean) instead charges all the entropy of the replacement labels beyond their information.

## Proof idea

1. **Match the posteriors.** Decision-equivalent experiments have the same law of the posterior. [Use a finite auxiliary seed](../Rati/Condensation/EquivalentLabels.lean) to generate replacement labels with those same posteriors on an extension. At this stage the labels need not be readable from the message.
2. **Keep a sparse table.** Preserve the law of the old message $S$ and all small marginals of the replacement labels. [Finite convex reduction](../Rati/Condensation/SparseLabels.lean) needs at most one entry per old message value plus $L_k$ extra entries. Publish the table index and [redraw the state word given the old message](../Rati/Condensation/ExactLabels.lean). This preserves its full prior and even the whole-word posterior assigned to each old message. It also makes the new labels readable.
3. **Count only the extra entries.** If every old message has probability at most $e^{-B}$, the additional entropy is at most $L_k e^{-B}$. In general, [`sparse_shortfall`](../Rati/Condensation/SparseEntropy.lean) adds just the expected shortfall $\mathbb E[(B+\log \Pr(S))_+]$.
4. **Bound rare short messages.** For each message value its surprise is at least the sum of the divergences of its one-letter posteriors from the prior. This sum has the same moments through order $k$ as a sum of independent bounded scores of mean $I(Z;T)$. [Even moments](../Rati/Condensation/TupleMoments.lean) bound the [shortfall at $B=nb$](../Rati/Condensation/LabelShortfall.lean). The table term decays exponentially in $n$ once $k/n$ is sufficiently small.

All estimates here are existence results with exact probability laws. They give no claim of an efficient sampler.
