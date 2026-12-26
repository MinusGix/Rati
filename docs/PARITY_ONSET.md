# Which masks help immediately above the crossing?

The [unrestricted optimum](PARITY_SOLUTION.md) first beats the fair binary value at noise **strictly above** $p_\star\approx0.15895568287411616$. Suppose the two mask laws have to be chosen in advance. Which pairs can still give a saving arbitrarily close to $p_\star$?

**Exactly those with events of probabilities $q_\star$ and $r_\star$, in either order.** These are the first and second mark probabilities of the [pin at the crossing](PARITY_PEAK.md), approximately $0.126737$ and $0.147186$. The test uses the exact real numbers. A rounded mark can agree to many digits and still fail it.

The two marks can belong to different binary laws. If the masks must be independent draws from **the same law**, three atoms suffice. Two atoms leave a nonzero interval above $p_\star$ with **no saving at all**, even when the common bias can vary with the noise.

## Three different comparisons

Write $b(p)=\min\{h(p)/2,\log 2-h(p)\}$ for the [fair binary minimum](NOISY_PARITY.md), $V(p)$ for the unrestricted minimum and $D_{\mu,\nu}(p)$ for the minimum with independent mask laws $\mu,\nu$. All three allow any finite extension, exact decoding and arbitrary private and shared records. Let $\mathcal E(\mu)$ be the set of probabilities of subsets under $\mu$.

| Question | Answer in Lean |
|---|---|
| Can *some* choice of laws beat $b(p)$? | [`helps_iff`](../Rati/Condensation/ParitySolution.lean) gives $p>p_\star$. |
| Can $\mu,\nu$ get arbitrarily close to $V(p)$ at a given $p>p_\star$? | [`fixed_eq_iff`](../Rati/Condensation/ParityFixedValue.lean) requires the [two events at that noise](PARITY_EQUALITY.md#the-event-test). Missing them gives a positive gap. |
| Can $\mu,\nu$ beat $b(p)$ arbitrarily close above $p_\star$? | [`onset_iff`](../Rati/Condensation/ParityOnset.lean) requires the two events **at the crossing**. |

For the last line the condition is
$$
(q_\star,r_\star)\in
(\mathcal E(\mu)\times\mathcal E(\nu))\cup
(\mathcal E(\nu)\times\mathcal E(\mu)).
$$

There is a useful strengthening in each direction.

* If it holds, the same events and priority order work for **every** $p_\star<p\le0.17$. Use a mark only on the chosen parity bit and give the first reader priority in a collision. The [fixed-mark comparison](../Rati/Condensation/ParityIntersection.lean) proves all three costs fall below the gate budget.
* If it fails, there is an $\varepsilon>0$ such that $D_{\mu,\nu}(p)=b(p)$ throughout $0<p<p_\star+\varepsilon$. This is [`fixed_plateau`](../Rati/Condensation/ParityPlateau.lean). The interval may depend on the pair.

For instance, a common law of masses $(q_\star,r_\star-q_\star,1-r_\star)$ works throughout the first interval. Use the first atom for the first reader and the first two atoms for the second. At $p_\star$ itself this construction ties the gate. At higher noise the construction guarantees a saving, while equality with $V(p)$ is a separate test.

## The best common law

Define $C_k(p)$ as the minimum of $D_{\mu,\mu}(p)$ over a common alphabet of size at most $k$, for $k\ge1$. The two copies are independent. [ParityCommonValue](../Rati/Condensation/ParityCommonValue.lean) proves the minimum exists, depends continuously on $p$ and satisfies
$$
C_k(p)=V(p)\quad\Longleftrightarrow\quad p\le p_\star\ \text{or}\ k\ge3.
$$

For every fixed $p>p_\star$, `binary_gap` gives a single $\delta(p)>0$ such that **all** common binary biases, extensions and records cost at least $V(p)+\delta(p)$. Even a sequence of biases tending to zero cannot evade the bound. It is consistent with the [near-independence asymptotic](PARITY_HIGH_NOISE.md), where identical biases capture a fraction tending to one of the unrestricted saving.

The key is [finite attainment and continuity](CONDENSATION_MINIMUM.md). With fixed masks, $4|\operatorname{supp}\mu|\,|\operatorname{supp}\nu|+2$ worlds suffice. Alternatively use a hidden independent seed with at most three values. [ParityMaskTable](../Rati/Condensation/ParityMaskTable.lean) extends the value to closed mask simplices, interpreting zero probabilities by deleting the corresponding outcomes. [Refining a report](../Rati/Condensation/TwoReaderRefinement.lean) at fixed mutual information can only help. So an optimal common law with fewer atoms can also be realized by splitting masses to fill the available alphabet.

## Why there is an interval

Strict separation from $V(p)$ alone permits an improvement smaller than the unrestricted saving at every $p>p_\star$. To rule out even that possibility near the crossing we need something that distinguishes the two optimal partitions **at** the crossing.

1. Any candidate beating the gate has $H(S\mid X)+H(S\mid Y)<h(p)$ for its shared record $S$. By [concentration](../Rati/Condensation/ParityConcentration.lean), some shared label has mass greater than $\exp(-h(p))$.
2. Minimize at those same mask laws before taking limits. The bounded seed and finite alphabet then work for every noise and every bias. Impose the two **closed** conditions that the largest excess is at most $h(p)/2$ and some shared label has mass at least $\exp(-h(p))$. [SeedLabel](../Rati/Condensation/SeedLabel.lean) proves closedness after eliminating the seed and record maps.
3. A limit at $p_\star$ would therefore be an optimizer with a frequent label. [The agreement gate](../Rati/Condensation/ParitySquareGate.lean) has no such label. The [classification of all optimizers](../Rati/Condensation/ParityAllTies.lean) leaves only priority flags. [`fits_of_contender`](../Rati/Condensation/ParityContender.lean) extracts the two required events.
4. For a common binary law the two distinct positive rates sum to less than one. They require at least three atoms. Even the boundary laws with only one atom fail. Compactness excludes the **entire** binary simplex on one neighborhood of the crossing.

Thus [`binary_plateau`](../Rati/Condensation/ParityPlateau.lean) gives $C_2(p)=b(p)>V(p)$ on an open interval to the right of $p_\star$. It supplies no numerical width. [A one-sided flag](PARITY_MASKS.md#when-does-a-single-left-flag-suffice) already proves $C_2(p)<b(p)$ for every $0.17\le p<1/2$. These statements leave open the exact onset and the shape of the improving set for identical binary masks.

All theorem names here are in `Rati.Condensation.NoisyParity.Masks` or its indicated subnamespaces. The [examples](../examples/Condensation.lean) distinguish the fixed-law test, the common binary gap and the common interval. Run `lake build examples.CondensationAudit` for the proofs and axiom check.
