# How quickly can a public observation reach its limiting price?

Fix two reports of a finite state $Z$. The observer wants a finite signal $T$ with channel $K$ from $Z$. For one iid word of length $n$, a message must give [exact product views](CONDENSATION_GENERAL.md) on every preselected tuple through size $k$. The observer can use the **whole message**. Write $V(K)$ for the least [one-draw forecast price](CONDENSATION_GENERAL.md#the-test-uses-just-one-draw) among forecasts that can simulate $K$.

**For every $1\le k\le n$ the total cost lies between**

$$
nV(K) \quad\text{and}\quad nV(K)+A\sqrt{nk}.
$$

The lower bound holds for every code. The upper bound is achieved by some code with a finite, source- and target-dependent constant $A$. Both include independent private masks of any finite sizes and laws. There is no restriction on zeros in the channel or on how much information each label conveys. See [`finite_window`](../Rati/Condensation/RootWindow.lean), [`price_root`](../Rati/Condensation/ExactRoot.lean) and the [checked example](../examples/Condensation.lean) in `CondensationExamples.Words`.

For a fixed tolerance $a\ge 0$, minimize the price over channels within worst-row total variation $a$ of $K$. [`price_approx_root`](../Rati/Condensation/ExactRoot.lean) selects one such channel on the original output alphabet and gives the same upper bound at that minimum. That channel, fixed across all lengths, is realized exactly. The tolerance is a one-letter constraint. It need not bound the distance between entire product channels by $a$.

## When is the square root necessary?

Let $R$ be the unconstrained limiting price. Suppose the source is imperfect, so $R>0$, and the requested channel is attainable at $R$. Let $M=R+I(X;Y)$, where $X,Y$ are the two reports.

* **If $I(Z;T)=M$**, the extra price for $3\le k\le n$ is exactly of order $\sqrt{nk}$. The positive lower constant works for all such channels of the given source, and for every information-preserving refinement of the reports. See [`optimal_root`](../Rati/Condensation/RootWindow.lean).
* **If $I(Z;T)<M$**, the extra price for $2\le k\le n$ is at least of order $k\log(en/k)$ by the [information-loss theorem](CONDENSATION_CUTOFF.md#what-a-loss-of-information-costs). The square-root upper bound still applies. For [noisy parity](CONDENSATION_PRICES.md) a different construction attains the smaller bound for each fixed signal of this kind.

The first test can also be made directly on the joint probability table. It holds precisely when the requested signal is itself a minimizing forecast. The [equivalence](../Rati/Condensation/InformationPin.lean) uses attainability at $R$. Information alone does not certify that a channel is attainable.

There is a uniform statement even when the observation changes with the length. [`root_near`](../Rati/Condensation/RootWindow.lean) gives constants $c,d>0$ depending only on the source and reports. For $3\le k\le n$, an attainable observation losing at most $d\sqrt{k/n}$ nats of information still costs at least $nR+c\sqrt{nk}$. This is a lower bound. The constant in the upper bound at the top of the page may depend on the observation.

## Lower bound from a change of measure

Given one public message, let $q_i$ be the posterior of state $Z_i$. The conditional word has the same marginal laws as the product $\prod_i q_i$ through order $k$. The product can therefore be used to evaluate a nonnegative test involving at most $k-1$ positions at a time, even after multiplying by a sum of individual log likelihoods.

For a one-letter posterior $q$ put
$$
g(q)=\log\max_z\frac{q(z)}{\mu(z)}-D_{\mathrm{KL}}(q\Vert\mu),\qquad
\lambda=\min_z\mu(z)>0.
$$
The state alphabet is the support of the prior $\mu$. For $k\ge3$ [`root_entropy`](../Rati/Condensation/InformationRoot.lean) bounds $H(S)$ directly in terms of $K$.

$$
H(S)\ \ge\ n I(Z;T)+\sqrt{nk/8}\;\lambda\,
\mathbb E\, g\big(\Pr(Z=\cdot\mid T)\big).
$$

1. At a most likely state **relative to the prior**, the posterior probability is at least $\lambda$. [Center and scale its indicator](../Rati/Condensation/RootMoments.lean) to get a test bounded by one with covariance $\lambda g(q)$ against log likelihood.
2. [Group the positions and use a product of quadratics](../Rati/Condensation/MomentRoot.lean) to move all those scores at once. The likelihood cap imposed by the prior gives the entropy inequality. A quadratic and a one-position score together require three positions.
3. Some posterior entries may vanish. Independently [redraw each state](../Rati/Condensation/SmoothMoments.lean) from the prior with small probability. This preserves the prior and the likelihood cap, and preserves agreement through order $k$ with the corresponding product of redrawn marginals. Apply the positive-case inequality and pass to the limit by continuity. The actual code is unchanged.

At a minimum on an imperfect source the average of $g$ stays [uniformly positive](../Rati/Condensation/PeakStability.lean). The reason is the [component theorem](CONDENSATION_CUTOFF.md#support-and-information-are-different). Meanwhile, writing $\Delta$ for total price above $nR$, [`word_entropy_pin`](../Rati/Condensation/InformationGap.lean) gives

$$
R(H(S)-nM)\le M\Delta.
$$

Putting the two bounds together proves the stated order. In noisy parity a [separate second-moment argument](CONDENSATION_ROOT.md) reaches $k=2$.

## Upper bound by successive halves

The [general construction](CONDENSATION_GENERAL.md#how-to-make-a-whole-message-safe-to-inspect) first reveals the component of the state and label in their joint support graph. Inside each component, one random input chooses a public label and a second input samples a state and a finer forecast. A score measures the log likelihood of the state given that forecast relative to the component prior.

A single cutoff that covers almost all words has to pay for some rare cases on every message. Instead, pay different amounts for different parts of the law.

1. [Set aside half the probability](../Rati/Condensation/ScorePortion.lean) under a ceiling on an additive score. Make the small marginals exact on both halves. Repeat on the remainder. At step $j$ the excess ceiling is at most a constant times $(1+j)\sqrt{nk}$, and the probability of reaching that step is $2^{-j}$. A [finite number of steps](../Rati/Condensation/ScoreLayers.lean) suffices because all scores are bounded.
2. [Apply this twice](../Rati/Condensation/TapeStages.lean). Split on the expected score of the label word, then on the remaining score of the private randomness given that word. Use the same probabilities in the second split for every label word. This keeps the choice of layer from disclosing extra information about a small group of labels.
3. [Sample a short table](../Rati/Condensation/TapeStageSample.lean) for each pair of layers. The extra log cost of sampling accurately grows linearly in the layer numbers, so it is bounded on average. Every table already has the desired small marginals.
4. Average the tables, then [correct their full state law once](../Rati/Condensation/TapeAdjust.lean). [`root_budget`](../Rati/Condensation/TapeRootBudget.lean) bounds all three entropy charges. This construction gives existence, without a polynomial-time encoder or a claim that its constants are small.

The two graphs play different roles. The graph of the **reports** constrains which forecasts minimize price. The graph of the **state and requested label** lets the construction handle arbitrary forbidden transitions, including targets whose minimum is strictly larger than $R$.
