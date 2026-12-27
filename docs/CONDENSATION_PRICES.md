# Two decision comparisons determine the price

Choose any fixed finite experiment $K$ about two fair bits $X,Y$ with $\Pr(X\ne Y)=p$, $0<p<1/2$. For example, $K$ might give a guess, occasionally abstain, or say for certain when the bits disagree. Here is how to tell how much the two readers pay to make $K$ public.

Generate $n$ independent pairs. A joint encoder sends one public message $S$ plus private records that let the readers recover their respective words exactly. The public message must decode to labels $T^n$. For **every** ordered selection of up to $k$ distinct positions, the selected labels must have exactly the prescribed product channel given the selected pairs. They must also suffice to simulate the **entire** message about those pairs. This second condition prevents the rest of the message from improving any decision on the selection. See [the definition and quantifiers](CONDENSATION_EXACT.md#the-quantifiers).

Let $R$ be the [limiting unconstrained excess](CONDENSATION_BLOCKS.md#the-binary-formula) in nats per pair. The table gives the order of the **extra total price above $nR$**. Compare $K$ to the [optimal binary experiment](CONDENSATION_EXPERIMENTS.md#the-parity-result) $B$. An arrow means an exact simulation by one randomized postprocessing, valid at every state.

| Can $B$ simulate $K$? | Can $K$ simulate $B$? | $k=1$ | $2\le k\le n$ | Example |
| --- | --- | --- | --- | --- |
| Yes | Yes | $1+\log n$ | $\sqrt{nk}$ | Publish the bit |
| Yes | No | $1+\log n$ | $k\log(en/k)$ | Erase the bit with fixed positive probability |
| No | Either | $n$ | $n$ | Publish disagreement |

Each entry means upper and lower bounds up to positive factors depending only on $p,K$. The lower bound holds for every feasible code. The upper bound gives a code. Both hold simultaneously for all $1\le k\le n$ and **all finite independent private masks**, even if their laws change with $n$. More generally, both readers may receive refinements that preserve their mutual information.

[`public_price_plain`, `public_price_on` and `priceScale`](../Rati/Condensation/ParityPriceClasses.lean) use the price **per pair**, so divide the table by $n$. The first row uses the jump [from one inspected position to two](CONDENSATION_SINGLE.md). The second uses [the cost of forecasts hidden from the public](CONDENSATION_HIDDEN.md) and the [overlap construction](CONDENSATION_OVERLAP.md). The third follows from the quantitative comparison below and the option of publishing the independent label word. For the example in that row, all four input states give both bit values positive probability. A randomized function of the bit alone cannot announce disagreement with certainty.

The constants in the table need not be uniform as a channel changes. In particular the order for a fixed positive erasure probability does not settle the crossover when that probability vanishes with $n$.

## How far outside the attainable set?

Write $\delta(B,K)$ for the least possible maximum row total variation when simulating $K$ from $B$. [Equivalently](LEARNING_COMPARISON.md), this is the largest gain of $K$ over $B$ in a bounded decision problem, allowing any prior. Let $v$ be the price per pair. Suppose an observer gets $S$ and an independently chosen uniform position and can simulate $K$ about that pair to error $\varepsilon$. Then

$$
\boxed{\quad (\delta(B,K)-\varepsilon)_+^2\le C_p(v-R).\quad}
$$

Here **one constant** works for every finite alphabet and even a changing target. The bound needs only the indicated simulation. It needs neither the reverse simulation nor exact views. It applies also to the limiting [one-draw region](CONDENSATION_EXPERIMENTS.md#the-finite-optimization-behind-the-result). See [`Controls.region`, `code` and `code_on`](../Rati/Condensation/ParityDistanceRegion.lean).

There is a stronger version for positions with different tasks. If the experiment at position $i$ can simulate $K_i$ with error $\varepsilon_i$, then the total additional price $\Delta$ satisfies

$$
\sum_{i=1}^n (\delta(B,K_i)-\varepsilon_i)_+^2\le C_p\Delta.
$$

For instance, if each of $m$ positions can beat the bit by a fixed margin $a>0$ on its own bounded task, then $m\le C_p\Delta/a^2$. The other positions and their tasks can be arbitrary. At logarithmic overhead, only logarithmically many positions can do that.

## Why the square appears

Let $L_i$ reveal $S$ **and the preceding pairs** about pair $i$. The [strongest comparison here](../Rati/Condensation/ParityDistanceLetters.lean) is

$$
\sum_{i=1}^n\max\{\delta(B,L_i)^2,\delta(L_i,B)^2\}\le C_p\Delta.
$$

Dropping the past preserves the bound from $B$ to the visible experiment. The reverse can fail completely, as in [exact silence](CONDENSATION_OVERLAP.md).

1. The [support inequality](../Rati/Condensation/ParityOrderDefect.lean) has two equality posteriors $P_0,P_1$. Let $d(q)$ be its slack at posterior $q$. [Stability](../Rati/Condensation/ParityRigidityStability.lean) bounds the relative entropy to the closer one by a constant times $d(q)$. Pinsker bounds the squared total variation by half that relative entropy.
2. Fix a prior and a bounded decision problem. Let $V(q)$ be the optimal posterior score, weighting the payoff at each state by the ratio of the decision prior to the source prior. This ratio is at most $2/p$. Under $P_b$ the first report equals $b$ with probability $1-p$. One function of this report fits **both** scores exactly,
   $$
   f(x)=\frac{(1-p)V(P_x)-p V(P_{1-x})}{1-2p},
   \qquad E_{P_b}f(X)=V(P_b).
   $$
   Averaging the linear term $E_q f$ over the actual posteriors gives the same source expectation for every experiment. The residual $V(q)-E_q f$ vanishes on both reference posteriors and is Lipschitz in total variation. This controls the difference in either direction, uniformly over tasks. [`Interpolates.deficiency_sq`](../Rati/Condensation/PosteriorInterpolation.lean) works for any family of reference posteriors admitting bounded interpolation. [`Distance.controls`](../Rati/Condensation/ParityDistanceBit.lean) supplies it for parity.
3. The [chain rule for the support slack](../Rati/Condensation/ParityOrderSubset.lean) charges each expected $d(q_i)$ against the increment when pair $i$ is added to the past. The increments telescope, and the [total is at most $\Delta$](../Rati/Condensation/ParityOrderSupport.lean).

## An exact answer at full inspection

For **any finite source, reports and channel**, take one label $T$ with the prescribed conditional law. Let $J(T)$ denote the one-letter [objective for this fixed public label](../Rati/Condensation/TwoReader.lean). At $k=n$ and with the original reports, the optimal total price is exactly $nJ(T)$. Every valid message incurs

$$
J(S)=nJ(T)+H(S\mid T^n).
$$

Indeed $S$ and $T^n$ are equivalent experiments about the whole state word and $T^n$ is readable from $S$. This fixes each reader's conditional entropy given the message. Only the entropy of the public label can change the price. The [independent label word](../Rati/Condensation/ExactProduct.lean) attains equality for the minimum. See [`full_price` and `exact_full_iff`](../Rati/Condensation/ExactFull.lean).

This endpoint also explains why the table classifies **orders**, even for equivalent observations. Appending independent public randomness leaves every decision unchanged, yet at full inspection its entropy is charged at every position. On a sufficiently small fraction of positions the [relabeling theorem](CONDENSATION_LABELS.md#changing-the-labels-of-an-informative-signal) gives an exponentially small charge in the inspection size whenever the original observation is informative.
