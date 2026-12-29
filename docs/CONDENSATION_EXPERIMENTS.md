# Which experiments can a public message realize?

Imagine choosing a shared message today and learning tomorrow which decision a third reader needs to make. It matters whether the message can answer that question. It also matters whether the reader can use the rest of the message to answer **other** questions.

For noisy parity there is an exact answer at the [optimal long-word cost](CONDENSATION_BLOCKS.md#the-binary-formula). Pick any finite randomized rule on the reference bit. **The complete public observation can be made exactly equivalent to the output of that rule.** Conversely every attainable finite experiment is of this form. The criterion is unchanged by independent private masks at either reader, of arbitrary finite size at each word length.

The observation at a uniformly sampled position includes the entire message and the index. Giving away the earlier pairs as well changes the answer. For [arbitrary finite sources](CONDENSATION_GENERAL.md), the same test that handles one random position also decides exact simultaneous realization on small tuples. [Merging states with identical reports](CONDENSATION_PROJECTION.md) gives a chain rule for the price.

For [any finite source and reference](CONDENSATION_MINIMAX.md), allowing a different code for every bounded task gives the same limiting decision guarantee as requiring one archive to work on all of them. The theorem also prices the two individual storage constraints and the joint constraint separately.

## The parity result

The hidden state is a pair of fair bits that disagree with probability $0<p<1/2$. The reference experiment $B$ flips the common value on an agreement with probability $q=p/[2(1-p)]$ and tosses a fresh fair coin on a disagreement. The [decision guide](CONDENSATION_DECISIONS.md#the-experiment-to-compare-against) gives the reverse conditional probabilities.

For example, take $p=1/5$, so $q=1/8$. Mark half the ones from $B$ and none of the zeros. A proposed public experiment has this probability of a mark in each state.

| State | $00$ | $01$ | $10$ | $11$ |
| --- | ---: | ---: | ---: | ---: |
| Mark | $1/16$ | $1/4$ | $1/4$ | $7/16$ |

A suitable message can produce the mark **exactly** at every positive length with [logarithmic extra entropy](CONDENSATION_FINITE.md). Conversely, an observer with just the mark and fresh randomness can simulate the whole message and index to any prescribed accuracy in each state. By [decision comparison](LEARNING_COMPARISON.md#simulation-is-the-worst-decision-loss), any extra advantage the message gives on a task with rewards in $[0,1]$ is at most that error. This works simultaneously for every such task and prior on the four states. A signal that distinguishes $01$ from $10$ cannot be attained at this cost.

Allow a suitable sublinear overhead and [both simulations can be exact](CONDENSATION_EXACT.md). One message then works for every choice of up to [$k=o(n)$ positions at once](CONDENSATION_ORDER.md), including decisions that depend on all the chosen pairs jointly. For a fixed readout, [the sharp price](CONDENSATION_PRICES.md) depends on whether the bit can be recovered from it.

Write $\delta(P,Q)$ for the smallest worst-row total variation error of a randomized simulation of $Q$ from $P$. Let $M$ denote the entire message and its index, and let $L$ be a proposed finite experiment. The least possible limiting tolerance for **both** $\delta(M,L)$ and $\delta(L,M)$ is precisely
$$
\delta(B,L).
$$
At tolerance zero, the test is simply whether $L=G\circ B$ for a stochastic matrix $G$. [`region_iff_bit`, `attainable_iff_bit` and `masked_bit`](../Rati/Condensation/ParityAttainable.lean) give the three forms of this result. [Worked examples](../examples/Condensation.lean) are in `CondensationExamples.ParityWords`.

There is no conflict with [the history theorem](CONDENSATION_DECISIONS.md#one-simulator-for-every-decision). With earlier pairs available, every sufficiently efficient message is close to $B$ in both directions. Without the past, the observer might see as little as a constant experiment. Neither assertion identifies the law of the entire hidden word given the message.

Two different attainable observations can give the same prediction accuracy and still differ in other decisions. The [action comparison](CONDENSATION_ACTIONS.md) gives exact formulas for any pair of readouts and proves when a third action helps.

## The finite optimization behind the result

Let $Z$ have a positive law $\mu$ on $N$ states, and let $X,Y$ be the reports to recover. For a single-draw auxiliary $Q$ put
$$
\begin{aligned}
c &= I(Z;Q),\qquad a=H(X\mid Q),\qquad b=H(Y\mid Q),\\
P(Q)&=\max\{c+a-H(X),\, c+b-H(Y),\, c+a+b-H(X,Y)\}.
\end{aligned}
$$
This is the [three-coordinate tension cost](CONDENSATION_BLOCKS.md#the-many-pair-limit) plus $I(Z;Q\mid X,Y)$. The extra term pays for information about the state hidden by both reports. It vanishes whenever the pair determines the state. [`price` and `price_rates`](../Rati/Condensation/ExperimentPrice.lean) use nats throughout.

For a target $L$ with $d$ outputs, a cost budget $v$ and a tolerance $t$, the following are equivalent.

1. Some $Q$ satisfies $P(Q)\le v$ and $\delta(Q,L)\le t$.
2. For every $\varepsilon>0$, at every sufficiently large length $n$, a code with exact recovery at both readers has worst excess at most $n(v+\varepsilon)$. Its public experiment $M$ satisfies $\delta(M,L)\le t$ and $\delta(L,M)\le t$.
3. The same holds with $t+\varepsilon$ in both directions.
4. One fixed channel on the same label alphabet is within worst-row total variation $t$ of $L$ and admits [exact views on all small tuples](CONDENSATION_GENERAL.md) at limiting price $v$.

[`region_iff_sharp` and `region_iff_exact`](../Rati/Condensation/ExactRegion.lean) include the boundary. [`region_iff`](../Rati/Condensation/Attainable.lean) handles vanishing slack. The price charges entropy for the slots. There is no fixed bit length guarantee. The encoder may use a finite extension of the source, and a simulator is a single randomized rule independent of the hidden state. At $t=0$ both simulations can be exact. The [approximate construction](CONDENSATION_FINITE.md) offers a logarithmic overhead for arbitrary targets when reverse error can vanish with length.

[At most $Nd+2$ values of $Q$ suffice](../Rati/Condensation/FiniteSimulation.lean). Keep the $N$ source probabilities, two conditional entropies and $d-1$ output probabilities per state while increasing $H(Z\mid Q)$ weakly. This is a reduction of the mixture of posterior laws. The resulting [compact table](../Rati/Condensation/ExperimentRegion.lean) has rows summing to $\mu$ and can include zero columns. The bound concerns a single auxiliary. It places no restriction on the finite block alphabets.

For the converse, reveal the public message, the sampled position and the earlier **states**. The chain rule bounds the price of this auxiliary by the cost per position of the original code. It can ignore the prefix to do anything the public observer could do. Compactness closes the region when cost and error approach their limits. In particular, failure of the single-draw test rules out even a subsequence with vanishing slack in just the forward direction.

## How to hide exactly the right information

The [finite-length construction](CONDENSATION_FINITE.md#why-the-overhead-is-small) gives logarithmic extra entropy and a reverse error penalty of order $1/\sqrt n$ for every target, including asymmetric ones. A complementary argument using independent copies explains how hiding part of a signal works.

An ordinary cover of $Q$ already lets a reader draw $L$ when $L=G\circ Q$. The problem is that it may reveal all of $Q$. Simply applying $G$ to the public message can spoil the price paid by the two readers.

1. **Make the rule deterministic.** Attach an independent random table of actions to $Q$. [Evaluating the table](../Rati/Condensation/SimulatedSignal.lean) has law $G$ and leaves every conditional entropy of the state unchanged.
2. **Hide a position in a list.** Given the chosen output, draw $m$ independent copies of the original state and augmented signal conditioned on that output. Use a hidden uniform index to select the true state. Reveal the list of signals. Every entry agrees on the output. At any fixed index the original conditional entropies are unchanged. With the index hidden, even seeing the list of states gives a posterior determined by its histogram. The [extra information](../Rati/Condensation/HiddenPosition.lean) is at most $N\log(m+1)/m$ nats. [`hidden_simulation`](../Rati/Condensation/HiddenList.lean) turns this into a worst-row bound.
3. **Share the index across a group.** Use the same hidden choice for $\ell$ independent positions. Each reader pays at most the choice entropy once per group in the private conditional entropy bound. [Cover many independent groups](../Rati/Condensation/GroupPrice.lean). The original state word remains iid. The cover can reproduce the local experiment exactly, with a [vanishing benefit](../Rati/Condensation/GroupExperiment.lean) from inspecting the other letters.
4. **Handle every length.** Reveal the short remainder in full. [Optimal decision values](../Rati/Condensation/AppendScore.lean) average by length under concatenation. This controls the effect of the remainder uniformly over tasks and keeps the forward simulation exact. For positive $t$, apply the construction to the actual output of the near-simulator for $L$.

The choices of $m$, then $\ell$, then the number of groups are finite. This construction can be large. For the original informative parity experiment there is a simpler [explicit bound](../Rati/Condensation/ParityCoverRate.lean). Write $C_n$ for `Law.overhead 8 2 n`. That same code has excess at most $nr(p)+C_n$, reads the bit out exactly and incurs reverse error at most $\sqrt{C_n/(np)}$. Here $r(p)$ is the [limiting excess per pair](CONDENSATION_BLOCKS.md#the-binary-formula).

## Which refinements are free?

Suppose each new report still reveals the old one and the two readers gain no mutual information. A [coupling](../Rati/Condensation/DecisionRefinement.lean) transports any code to the refined source without changing the public experiment or increasing the price.

For the converse, adding to the new cost the decrease in $H(Z^n\mid\text{both reports})$ suffices, by [`price_refinement`](../Rati/Condensation/ExperimentRefinement.lean). This correction vanishes for independent masks. It also vanishes automatically when the original reports identify the state. [`of_refined`, `refinement_iff` and `masked_iff`](../Rati/Condensation/RefinedCode.lean) give the finite converse and the limiting equality. The extra private information can vary arbitrarily with word length subject to these conditions.
