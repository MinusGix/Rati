# How much does it cost to hide the bit?

Take $n$ independent fair bit pairs $Z_i=(X_i,Y_i)$ with disagreement probability $0<p<1/2$. A single public message $S$ must give [exact product observations](CONDENSATION_EXACT.md) of a fixed finite experiment $K$ on all tuples through size $k$. Write $\Delta$ for total worst excess above the [unrestricted limiting line](CONDENSATION_LENGTH.md) $nR$.

Suppose $K$ has different decision sets from the distinguished bit $B$. This includes complete silence, any positive probability of erasing the bit and every other strict garbling. For every $1\le k\le n$ the [Lean converse](../Rati/Condensation/ParityLatentPrice.lean) gives

$$
\Delta\ge c_{p,K}\,k\log(en/k),\qquad c_{p,K}>0 .
$$

Here and below $e$ is the base of the natural logarithm. The code uses the equivalent per-pair expression $\omega(k/n)$ with $\omega(t)=t(1-\log t)$. The bound holds uniformly under arbitrary finite independent private masks. It applies to every exact encoding even if $K$ lies outside the [attainable family](CONDENSATION_EXPERIMENTS.md).

For every fixed **strict garbling** the [matching construction](CONDENSATION_OVERLAP.md) now gives $\Delta\le C_{p,K} k\log(en/k)$. It uses short lists of private forecasts, the same sort of additional information whose cost the converse measures. For silence, [`Order.silent_price`](../Rati/Condensation/ParityStrictPrice.lean) states both bounds directly.

## A more general statement

Let $q_i$ be the conditional law of $Z_i$ given $S$. The [one-pair defect](CONDENSATION_LENGTH.md#the-budget-for-a-message) $d$ is zero only at the two posteriors of $B$. Fix any $\delta>0$. The same conclusion with constant $c_{p,\delta}$ holds under just two conditions.

* Given $S$, every set of at most $k$ pairs is independent.
* $\sum_i\mathbb E\, d(q_i)\ge n\delta$.

[`mean_lower`](../Rati/Condensation/ParityLatentPrice.lean) allows different observations at different positions and requires no decoder. For a fixed target, [the expectation is a decision invariant](../Rati/Condensation/ParityOrderChannel.lean). It vanishes precisely for experiments equivalent to $B$. The [sharper square-root bound](CONDENSATION_ROOT.md) handles those experiments for $k\ge2$.

## Where is the missing information?

A code can be close to optimal and leave the observer uncertain at every individual position. The [supplement theorem](../Rati/Condensation/ParityLatentRecord.lean) says that the missing information has a short description.

Fix a tolerance $\tau>0$. For any code there are an exceptional set $A$ and a supplementary record $T$ computed from $(S,Z_A)$ with the following properties.

* Both $|A|$ and the number of bits in $T$ are $O_{p,\tau}(\Delta)$.
* $(2w-1)H(T\mid S)\le 2\Delta$ with the [supporting price](../Rati/Condensation/ParityBlockKernel.lean) $w>1/2$.
* Every $i\notin A$ has expected defect at most $3\tau$ given $(S,T)$.

This is a statement about extra evidence for the observer. The original code already recovers both readers' reports exactly.

### Two finite maximizations

Let $D(A)$ be the [whole support defect on $A$](../Rati/Condensation/ParityOrderSubset.lean). It increases with $A$ and is bounded by $\Delta$. Maximize $D(A)-a|A|$ for a small positive constant $a$. Then $a|A|\le\Delta$ and every remaining position has increment at most $a$.

Look at one such position given the whole history $(S,Z_A)$. Choose $b_i$ to index the closer of the two optimal posteriors. The increment bounds the expected defect plus $w$ times the two conditional entropy losses from seeing only one's own history. By [stability at the spikes](../Rati/Condensation/ParityRigidityStability.lean) and [Pinsker's inequality under refinement](../Rati/Condensation/DivergenceRefinement.lean), the probability each reader assigns to their next bit is close in mean square to $p$ or $1-p$ according to $b_i$. These numbers are separated by a fixed positive distance. Thus both readers can [predict the same $b_i$](../Rati/Condensation/ParityLatentSide.lean) from $S$ and their own past. Choosing $a$ small makes $H(b_i\mid S,X_A)$ and $H(b_i\mid S,Y_A)$ at most any prescribed $\varepsilon>0$.

Now maximize $H(b_J\mid S)-\tau|J|$ over $J$ disjoint from $A$ and take $T=b_J$. Every remaining $b_i$ costs at most $\tau$ given $(S,T)$. Revealing $b_i$ restores a defect at most $\tau$, by [comparison to its chosen posterior](../Rati/Condensation/ParityLatentForecast.lean). Forgetting $b_i$ costs at most $2\tau$ more.

The [support inequality applied after revealing $T$](../Rati/Condensation/ParityLatentSubset.lean) gives

$$
(2w-1)H(T\mid S)
\le D(A)+w[H(T\mid S,X_A)+H(T\mid S,Y_A)]
\le\Delta+2w\varepsilon|J|.
$$

Since $H(T\mid S)\ge\tau|J|$, choosing $4w\varepsilon\le(2w-1)\tau$ proves the desired bounds.

## Why a short record cannot suffice

For $k\ge2$ take any supplement $T$. Write $q_i'$ for each posterior given $(S,T)$ and $V=\sum_i\operatorname{TV}(q_i,q_i')$. For $u=k/n$ and every $0<\varepsilon\le1$, [`Independent.variation`](../Rati/Condensation/MomentVariation.lean) gives

$$
\omega(u)\,\mathbb E V\ \le\
\varepsilon n\omega(u)+4H(T\mid S)+(13-4\log\varepsilon)k.
$$

To see the estimate, fix $s,t$ and center a test at each position so it is bounded by one under all states and witnesses the total variation shift. The tests may depend on the entire $s,t$. Their sum $W$ has expectation $V$ after conditioning on both. Given $s$ alone, all moments of $W$ through degree $k$ equal those obtained by drawing [independent copies](../Rati/Condensation/MomentCopies.lean) of the letters, including when some cells have zero probability.

Let $j$ be the largest even integer at most $k$ and $\alpha=\Pr(T=t\mid S=s)$. Jensen's inequality, the pointwise cap on conditional probabilities and the [product exponential bound](../Rati/Condensation/MomentTilt.lean) give

$$
\alpha\left(\frac{\sqrt u\,V}{k}\right)^j
\le \mathbb E\left[\left(\frac{\sqrt u\,W}{k}\right)^j\middle|S=s\right]
\le 2\exp(2k).
$$

If $V\ge n\varepsilon$, taking logarithms yields $n\omega(u)\le4(-\log\alpha)+(13-4\log\varepsilon)k$. Use $V\le n$ in this case and the direct bound $V<n\varepsilon$ otherwise. Averaging gives the estimate.

Finally [continuity on the four-cell simplex](../Rati/Condensation/ParityLatentTransfer.lean) bounds the change of defect by an arbitrarily small tolerance plus a fixed multiple of total variation. The supplement therefore has to move a positive fraction of the posteriors, unless the exceptional set already costs order $n$. The term proportional to $k$ is covered by $\Delta\ge k\delta$, obtained by averaging the defect over subsets of size $k$. [Combining the inequalities](../Rati/Condensation/ParityLatentCost.lean) gives the stated lower bound. For $k=1$ use the [unrestricted logarithmic converse](CONDENSATION_LENGTH.md).
