# One message, many exact experiments

Pick two fair bits that disagree with probability $0<p<1/2$. Take $n$ independent pairs. Can an efficient message tell you **nothing** about any ten pairs, even if you can use the whole message to make a joint decision about them?

Yes. Ten can grow to any $k=o(n)$. This is [the sharp cutoff](CONDENSATION_ORDER.md). Hiding every set comprising even one per cent of the word requires strictly more per pair. You can also choose something much more informative than silence. The same result holds for every randomized readout of the [distinguished bit](CONDENSATION_EXPERIMENTS.md#the-parity-result) $B$. The message can answer every such query for the **chosen readout**, with precisely the intended information.

The [general exact theorem](CONDENSATION_GENERAL.md) handles any finite two-reader source, including forbidden transitions, with a one-draw test at each budget. Here the test reduces to a single bit, and one can also determine the extra cost at finite length.

## The quantifiers

Fix a finite channel $K$ from one pair to a label. Let $R(p)$ be the [limiting excess](CONDENSATION_BLOCKS.md#the-binary-formula) in nats per pair. [`exact_iff_bit`](../Rati/Condensation/ParityExact.lean) equates these conditions.

1. $K=G\circ B$ for some randomized readout $G$.
2. For every $\varepsilon>0$ there is a $\delta>0$ such that for **all** $1\le k\le\delta n$ there is a code of excess at most $n(R(p)+\varepsilon)$ with the following properties.

   * The source word has its prescribed iid law. The public message $S$ determines a word $Y^n$ of labels.
   * Choose any ordered tuple $J$ of at most $k$ distinct positions in advance. Conditional on the states $Z_J$, the labels $Y_J$ have channel $K^{\otimes |J|}$. Each selected pair is used once.
   * For this experiment, a randomized rule given only $Y_J$ reproduces the distribution of **the entire message** $S$ in every input state $Z_J$. It works for every decision problem and prior on the tuple.

[`ExactViews`](../Rati/Condensation/ExactViews.lean) requires one decoder for the whole word. The reverse rule can depend on the positions. The experiment averages over the other source positions with their original law. The theorem allows dependencies across the full label word. Choosing positions after seeing the message can bias the selected states.

[`ExactAt.vanishing`](../Rati/Condensation/ExactCode.lean) gives the result for each sublinear sequence $k(n)\ge1$. For any fixed price allowance it also gives a positive fraction of the block. [`ExactViews.sampled`](../Rati/Condensation/ExactSample.lean) recovers the original observer with an independent uniform index. [`exact_masks_iff_bit`](../Rati/Condensation/ParityExactMasks.lean) allows arbitrary independent private masks with laws and sizes varying with length.

For a prescribed sequence $1\le k(n)\le n$, [`exact_order_iff`](../Rati/Condensation/ParityOrder.lean) gives both conditions. The channel must be a readout of the bit, and $k(n)/n\to0$. The converse holds even if the only requirement on each tuple is conditional independence given the full message, in which case only the size condition remains.

The [complete order of the extra price](CONDENSATION_SINGLE.md) for the bit is $1+\log n$ for singletons and $\sqrt{nk}$ for $2\le k\le n$, in total. Every fixed readout that loses some of the bit's information has [extra total price of order $k\log(en/k)$](CONDENSATION_OVERLAP.md). This includes exact silence.

All the equalities above are exact at finite length. The **price** approaches the optimum. [No fixed positive length](CONDENSATION_BLOCKS.md) attains that limiting price. The construction uses a finite randomized encoder and proves existence. It supplies neither a fast coding algorithm nor a bound on the running time of a decoder.

## Decisions and simulation error

The [four fixed binary bets](../Rati/Condensation/ParityExactMasks.lean) still decide the whole question. For an arbitrary target $K$, let $a=\delta(B,K)$ denote the minimum worst-row simulation error from the bit. A best simulator outputs a channel $L=G\circ B$ whose rows are within $a$ of the corresponding rows of $K$. Implement $L$ exactly. With a uniform index, **both** simulation errors are then at most $a$, for every sufficiently large length at each positive price allowance. [`exact_radius` and `exact_masked_radius`](../Rati/Condensation/ParityExactRadius.lean) prove this is the sharp limiting radius. The radius here is for one position.

At $p=1/5$, one message can realize a flip of the distinguished bit with probability $1/6$ and another an erasure with probability $1/3$. Both have **exactly** $70\%$ accuracy for predicting either report. The best gain on switching from the first to the second is $1/18$ with two actions and $1/15$ with three. Changing the erasure rate to $1/7$ attains the maximum gap $1/70$. [`exact_pair` and `exact_bonus`](../Rati/Condensation/ParityPublicExact.lean) transfer the [sharp action formula](CONDENSATION_ACTIONS.md) to pairs of actual messages of the same length.

The [approximate construction](CONDENSATION_FINITE.md) gives an overhead of order $\log n$ for the whole block and a quantitative bound on extra decision value. It gives an explicit example at length 250,000. That cutoff applies to its approximate comparison.

## Why exact correction works

The [positive-mixture construction](../Rati/Condensation/ExactRate.lean) starts with a positive mixture $\mu=\sum_b w_b P_b$ of positive laws on $N$ states. All posteriors have the same divergence $D(P_b\Vert\mu)=I$. Parity has two posteriors related by swapping the bits' values. A [finite independent seed](../Rati/Condensation/MixtureReadout.lean) turns any random readout into a function of the fine label without changing the price or divergences.

Write $P_h$ for the product posterior of a fine word $h$. The obstacle is that sampling a small list of words usually perturbs the state law. Fixing it naively can reveal extra information about a selected pair. The solution is to keep the errors invisible to all tests involving up to $k$ letters throughout the construction.

1. **Trim the likelihood tail.** For each $h$, [keep a subdistribution](../Rati/Condensation/TrimLikelihood.lean) $a_h P_h$ with a uniform likelihood cap. Its mass is $1-t$ where $t=k/n$, its small marginals are exactly $(1-t)$ times those of $P_h$, and $a_h\le 1-t/2$ pointwise. [Finite separation](../Rati/Condensation/BalancedTrim.lean) and a [bound on sums of local tests](../Rati/Condensation/LowDegreeTests.lean) ensure that the cap and moment constraints are compatible.
2. **Choose short lists twice.** [Split the fine word distribution](../Rati/Condensation/SparseTables.lean) into tables of short lists. Every table preserves the small marginals of the fine labels. Every row has a single public label word and preserves the corresponding conditional marginals. The encoder publishes the table and row, keeping the fine word hidden inside the row.
3. **Sample tables.** [Relative sampling](../Rati/Condensation/DesignCost.lean) approximates the trimmed state mass simultaneously at every word. The error $e$ divided by $\mu^{\otimes n}$ is uniformly small. All its low-order moments vanish exactly.
4. **Correct using the reserve.** [Lift the error](../Rati/Condensation/LiftDecomposition.lean) to functions $d_h$ with zero local moments under each $P_h$. They satisfy $\sum_h w^{\otimes n}(h)P_h d_h=e$ and $|d_h|\le t/2$. The [reserve](../Rati/Condensation/ExactSplit.lean) $(1-a_h+d_h)P_h$ is nonnegative, restores the exact source law and keeps every required marginal. The public message includes the branch.
5. **Check the whole message.** Its [posterior on the selected states](../Rati/Condensation/LocalObservation.lean) is the product of the one-position posteriors given their public labels. [Joint laws](../Rati/Condensation/JointSubword.lean) identify the forward channel. [Conditional entropy charges](../Rati/Condensation/LocalCharge.lean) bound the private descriptions using only exact one-position laws.

## The price of inspecting a fraction

Counting ordered tuples wastes a factor of $k!$. The list construction uses $\binom nk M^k+1$ entries at most, where $M$ is the fine label alphabet size after adding the seed. The local test and correction bounds both follow [Pascal's recurrence](../Rati/Condensation/TruncatedBinomial.lean). For $0<t\le 1$,

$$
\sum_{j=0}^k \binom nj A^j \le (1+At)^n t^{-k}.
$$

Take $t=k/n\le 1/2$ and write $m(t)=t-t\log t$. Choose $C\ge1$ with $C P_b(z)\ge1$, and $B_0$ bounding $|\log(P_b(z)/\mu(z))-I|$. [`surcharge`](../Rati/Condensation/ViewPenalty.lean) bounds the extra price **per pair** by

$$
(1+2B_0^2)\sqrt{(2C+4)m(t)}
+\left[23+\log M+\log(1+32(2+N))+4\log C+3M\right]m(t).
$$

This sufficient bound tends to zero and can be loose. A [construction with several reserves](CONDENSATION_ROOT.md#building-a-matching-message) improves the bound to $O(\sqrt{t})$ per pair, which has [matching order](../Rati/Condensation/ParityRoot.lean) for the distinguished bit through any $2\le k\le n$. The general sufficient hypothesis is on the **fine** posteriors. The target can merge their labels or randomize them.

## Checking the statements

Run `lake build Rati.Condensation.ParityExactRadius Rati.Condensation.ParityPublicExact` for the exact experiment and decision results. The [worked examples](../examples/Condensation.lean) include a growing set of positions, changing masks, and two messages tying on the prediction tasks.
