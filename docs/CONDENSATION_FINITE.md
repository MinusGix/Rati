# What can a finite public message reveal?

At noise $p=1/5$, there exist two codes on **250,000 pairs** with all three properties below.

* Each costs at most $0.0065$ nats per pair above the limiting excess.
* From the whole message and the index of a uniformly chosen position, the best prediction of either bit succeeds between $70\%$ and $70.5\%$ of the time for either code.
* Switching from the first message to the second improves the optimal reward on one three-action task by **at least $1/500$ more** than on any two-action task. All rewards lie in $[0,1]$.

The [Lean example](../examples/Condensation.lean) in `PublicDecisions` proves existence and checks the constants. The [calculator](../examples/parity_actions.py) estimates the bounds for other lengths. Neither constructs the large codebooks. The length is a sufficient condition and may be quite conservative.

For parity there is also an [exact singleton construction](CONDENSATION_SINGLE.md) at the same logarithmic order of overhead. It applies to every named position and gives exact equality of the experiments for every readout of the bit. The numerical estimates here use the explicit approximate construction.

## A guarantee at every length

Let $Z$ have a positive law $\mu$ on $N$ states, with two reports $X,Y$ determined by $Z$. Fix a channel $K$ with $d$ possible outputs. The [single-draw test](CONDENSATION_EXPERIMENTS.md#the-finite-optimization-behind-the-result) asks whether an auxiliary at price at most $v$ can simulate $K$ to worst-row total variation error $a$.

**Exactly when the test passes**, for every $n\ge1$ there is a code on $n$ independent draws with public observation $M$ consisting of the entire message and a uniform position. The state of this experiment is $Z$ at the selected position. For any fixed $0<m\le2\min_z\mu(z)$ the guarantees are
$$
\begin{aligned}
\text{total excess}&\le nv+C(N,d,n),\\
\delta(M,K)&\le a,\\
\delta(K,M)&\le a+\sqrt{(Nd-1+\log N)/(nm)}.
\end{aligned}
$$
Here $\delta(P,Q)$ is the smallest worst-row simulation error from $P$ to $Q$. All logarithms are natural. The source word has **exactly** the iid law. The encoder may use an auxiliary finite random seed. The same characterization holds with independent finite private masks, allowed to change with length.

For [noisy parity](../Rati/Condensation/ParityFiniteReadout.lean), take $N=4$, $m=p$ and $v=r(p)$, the [optimal limiting excess](CONDENSATION_BLOCKS.md#the-binary-formula). The test reduces to $\delta(B,K)\le a$, where $B$ is the reference bit. In particular, every randomized readout of $B$ is available with **zero forward error**. The converse uses a family of codes with vanishing overhead per pair. A single short code may exploit its price allowance.

Write $A=N(Nd+2)$. The explicit overhead in [`penalty`](../Rati/Condensation/SignalRate.lean) is
$$
C=2A\log(n+1)
  +\log\!\left(1+8[1+\log 2+n\log N]\,(n+1)^2\right)
  +2\log(1+nN).
$$
The [logarithmic upper bound](../Rati/Condensation/SignalBounds.lean) is
$$
C\le (2A+5)\log(n+1)+\log(1+8(2+N))+2\log(N+1).
$$
These are upper bounds on the **whole** overhead. No optimality of the constants is asserted. See [`quantitative_iff` and `quantitative_masks_iff`](../Rati/Condensation/QuantitativeRegion.lean).

## What the extra information is worth

Suppose $a=0$. An observer who sees the target output can simulate the message and index by [redrawing them conditional on that output](../Rati/Condensation/Redraw.lean). The mean relative entropy of the true observation from this simulation is at most
$$
b=(Nd-1+\log N)/n.
$$
Use the actual source prior. Every finite decision problem with rewards in $[0,1]$ satisfies
$$
V_K\le V_M\le V_K+\sqrt{b/2}.
$$
For a different prior $\pi$, multiply the upper error by $\sqrt{\sum_z\pi(z)^2/\mu(z)}$. [One simulator](../Rati/Learning/SimulationKL.lean) works across these changes. In particular, a small probability of one state need not inflate the error for decisions at the source prior.

Return to the example. The two target channels [flip with probability $1/6$ and erase with probability $1/3$](CONDENSATION_ACTIONS.md#what-attains-the-bounds). Their accuracies tie at $70\%$. The largest binary gain is $1/18$, while a three-action problem gains $1/15$. Let $e_2,e_3$ be the two upper errors with $d=2,3$. All binary gains between the actual codes are at most $1/18+e_3$, and a ternary gain is at least $1/15-e_2$. At the stated length, $e_2\le0.0041$ and $e_3\le0.005$. Subtracting leaves more than $1/500$.

## A converse for growing alphabets

The [sharp action formula](CONDENSATION_ACTIONS.md) applies to **arbitrary sufficiently efficient codes** as a limit. Fix $p$ and $\varepsilon>0$. There is a price slack $\eta>0$ such that for any two codes within $\eta$ of $r(p)$ per pair, even of different lengths, one three-action problem comes within $\varepsilon$ of the best gain over all finite tasks. One binary problem comes within
$$
\frac{[1-3p]_+^2}{8(2-3p)}+\varepsilon.
$$
The constant cannot be reduced. At every sufficiently large common length there are codes within $\varepsilon$ of $r(p)$ whose three-action advantage [equals that constant exactly](CONDENSATION_EXACT.md#decisions-and-simulation-error). At $p=1/5$ it is $1/70$, using the same flip and a different erasure rate, $1/7$.

Thus two actions suffice uniformly in the limit exactly for $p\ge1/3$. The [upper bound](../Rati/Condensation/ParityPublicOperational.lean) uses rigidity of efficient auxiliaries to approximate each code by a readout on its own alphabet. It has no explicit cutoff for the price slack. The [quantitative lower bound](../Rati/Condensation/ParityPublicFinite.lean) uses the finite construction above. [Exact attainment](../Rati/Condensation/ParityPublicExact.lean) uses a larger price allowance. These results do not assert exact equality for an arbitrary finite code.

## Why the overhead is small

1. **Keep a small auxiliary.** [Make the requested output $T$ a function of the fine signal $Q$](../Rati/Condensation/SmallReadout.lean). A reduction preserving that function needs at most $Nd+2$ auxiliary values and at most $A$ underlying atoms.
2. **Fix the histogram.** Within each histogram the iid law is uniform on an orbit of permutations. The [likelihood ratio](../Rati/Condensation/TypeInformation.lean) between the joint state and signal words and their product is constant on the support. Its log is exactly the mutual information for that histogram.
3. **Hide the fine signal.** Fix a coarse word with at least average total uncertainty across positions. [Thin the mixture](../Rati/Condensation/SparsePosterior.lean) to at most $1+nN$ fine words while preserving each state marginal. Each reader can afford a private index in that list. The public label reveals the coarse word.
4. **Use few permutations.** An average over all shuffles restores the state law. A [short list](../Rati/Condensation/RelativeSample.lean) approximates every word probability to relative precision $1/(n+1)$. [Rescale the weights](../Rati/Condensation/LawCalibration.lean) to get the exact law. The support stays fixed and the conditional entropies retain at least the fraction $1-1/(n+1)$. [Join the histogram classes](../Rati/Condensation/SignalCover.lean) and [charge the private words](../Rati/Condensation/SignalCharge.lean).
5. **Account for what the label leaks.** For an iid letter on $D$ symbols, the posterior given the histogram is its empirical frequency. Using $\log u\le u-1$, the other $n-1$ draws each contribute one in expectation to the probability ratio. The selected draw contributes at most $D$. Hence the [information about that draw](../Rati/Condensation/HistogramBias.lean) is at most $(D-1)/n$. [Apply this to $(Z,T)$](../Rati/Condensation/HistogramLoss.lean) and add the loss from rescaling. The [complete observation](../Rati/Condensation/SignalObservation.lean) has the stated mean relative entropy bound.

For positive tolerance apply the construction to the simulator's actual output and compose the two comparisons. The [finite converse](../Rati/Condensation/Attainable.lean) needs only the forward error.

## Checks

```sh
lake build Rati.Condensation.ParityPublicOperational Rati.Learning examples.CondensationAudit
lake env lean examples/Condensation.lean
python3 -B examples/parity_actions.py --length 250000
```
