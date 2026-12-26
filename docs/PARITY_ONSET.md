# Which masks help immediately above the crossing?

The [unrestricted optimum](PARITY_SOLUTION.md) first beats the fair binary value at noise **strictly above** $p_\star\approx0.15895568287411616$. Suppose the two mask laws have to be chosen in advance. Which pairs can still give a saving arbitrarily close to $p_\star$?

**Exactly those with events of probabilities $q_\star$ and $r_\star$, in either order.** These are the first and second mark probabilities of the [pin at the crossing](PARITY_PEAK.md), approximately $0.126737$ and $0.147186$. The test uses the exact real numbers. A rounded mark can agree to many digits and still fail it.

The two marks can belong to different binary laws. If the masks must be independent draws from **the same law**, three atoms suffice. Two atoms have their [own sharp threshold](#all-shared-records) $p_2\approx0.160109564507229877$, even when the common bias can vary with the noise.

If each sender must compute its own component of the shared record, the comparison changes. [Separate messages](PARITY_PARALLEL.md) have their own onset at $0.089119332\ldots$. For fixed laws, a gain somewhere is equivalent to a gain at $h(p)=\log 2/2$. The joint encoder in this guide can suppress one mark after seeing the other.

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

Thus [`binary_plateau`](../Rati/Condensation/ParityPlateau.lean) gives $C_2(p)=b(p)>V(p)$ on an open interval to the right of $p_\star$. Compactness alone gives no numerical width.

## One inverse for a common binary law

Suppose each reader applies any Boolean test to its own bit and mask. Announce the first positive test in a fixed order, or silence if both fail. Allow the old solution as well. For this class the first saving has a **sharp second threshold**
$$
0.160109564507229876 < p_\Delta < 0.160109564507229878 .
$$
In particular, **every** $p_\Delta<p<1/2$ admits a saving with two independent copies of one biased bit.

To test a budget $0\le t\le h(p)/2$, solve **one** equation for $q=q_p(t)$,
$$
\frac{h(pq)+h((1-p)q)}{2}=t.
$$
Mark with probability $q$ on bit one and zero on bit zero, on both sides. For this rule $H(S\mid Y)=t$ and $H(S\mid X)\le t$. Let $J_p(t)$ be its [joint cost](PARITY_PINNING.md) with these equal marks. The [minimum](../Rati/Condensation/ParityDiagonal.lean) is the unique solution of
$$
t=\min\{h(p)/2,J_p(t)\}.
$$
The joint cost falls strictly with $t$. This leaves only the sign of the residual at the gate. With $S$ evaluated at $q_p(h(p)/2)$,
$$
\frac{h(p)}{2}-J_p(h(p)/2)=I(S;X)-I(X;Y).
$$
The [residual](../Rati/Condensation/ParityDiagonalPin.lean) increases by at least the increase in $h(p)$. Its unique zero is $p_\Delta$. [Two comparisons at one trial probability](../Rati/Condensation/ParityDiagonalRoot.lean), $0.1274276987524783398$, certify the bracket.

**The bias can be found without nested inversions.** For a trial $q\in[0,1]$ form the announcement $S_q$ with equal marks as above. Use
$$
F_p(q)=\min\left\{
  h(p)/2-H(S_q\mid Y),\ I(X;Y)-I(S_q;X)
\right\}.
$$
[ParityDiagonalBias](../Rati/Condensation/ParityDiagonalBias.lean) proves that there is exactly one zero. A positive value puts the trial below the root and a negative value puts it above. Bisection on the full unit interval therefore suffices. At the root the minimum is $H(S_q\mid Y)$. Below $p_\Delta$ use the gate to attain it. At and above $p_\Delta$ the equal marks attain it and satisfy
$$
I(S_q;X)=I(X;Y),\qquad H(S_q\mid Y)\le h(p)/2.
$$
These conditions also suffice for optimality among all the ordered tests. Only the first reader's information needs to match here. With [different mask laws](PARITY_PINNING.md) the optimal two biases make both information equalities hold.

Why can the tests be taken equal? With a binary mask there is just one nonzero event probability below $1/2$. After the [reduction to small tests](../Rati/Condensation/ParityDiagonalTest.lean), the first test is either empty or uses at least this rate. A reply using a larger total rate must then have the same probability on both bits. Such a reply leaves the joint cost unchanged. [`Diagonal.test_lower`](../Rati/Condensation/ParityDiagonalTest.lean) also covers arbitrary private records and extensions preserving the shared partition.

## All shared records

**The two cutoffs coincide.** [ParityBinarySolution](../Rati/Condensation/ParityBinarySolution.lean) proves
$$
p_\star<p_2=p_\Delta,\qquad
C_2(p)<b(p)\quad\Longleftrightarrow\quad p>p_\Delta.
$$
This includes arbitrary finite extensions, private records and shared labels. The same one-comparison test decides whether *any* common binary bias can help. Give both marks the rate $q_p(h(p)/2)$. A saving is possible exactly if $I(S;X)>I(X;Y)$ for that announcement. The test evaluates a boundary point. A smaller mark gives the actual saving.

At $p_\Delta$ the gate and the ordered tests tie. This is also the [unique maximum of $C_2$](../Rati/Condensation/ParityBinaryPeak.lean), about $0.21992575884626178$ nats. Thus using different binary laws buys a strict improvement unavailable with identical ones on precisely $(p_\star,p_\Delta]$.

**The exact value follows from the same root.** Write $\beta(p)$ for the zero of $F_p$ above. [ParityBinaryMinimum](../Rati/Condensation/ParityBinaryMinimum.lean) gives
$$
C_2(p)=H(S_{\beta(p)}\mid Y)\qquad(0<p<1/2).
$$
There is also a [symmetric formula](PARITY_BINARY.md) that compares the gate with a single information root. Send both test results separately. At this root each report shares exactly $I(X;Y)$ with the message. It is unique on $[0,1]$ even before the gate comparison.

For $p>p_\Delta$ a fixed common binary law attains this value **exactly when** one atom has probability $\beta(p)$. At and below the tie any common bias can use the gate. The [proof guide](PARITY_BINARY.md#the-tangent-at-the-proposed-width) explains how the converse covers hidden randomness even when the marks on opposite reports could disagree.


### Fixing the common bias

The [critical probability](../Rati/Condensation/ParityBinaryEnds.lean) $q_\Delta=\beta(p_\Delta)$ satisfies
$$
0.127427698752478337<q_\Delta<0.127427698752478343.
$$
A **fixed** common binary law helps arbitrarily close above $p_\Delta$ if and only if one of its atoms has mass $q_\Delta$. This is [`binary_onset_iff`](../Rati/Condensation/ParityBinaryOnset.lean). The forward implication has a quantitative form. For $p_\Delta<p\le0.16011$, a saving requires some atom of mass $a$ with
$$
|a-q_\Delta| < 168(p-p_\Delta).
$$
For the reverse implication, keep the same marks of rate $q_\Delta$ on both sides. They work for **every** $p_\Delta<p\le0.17$. In fact any two laws with such events satisfy
$$
b(p)-D_{\mu,\nu}(p)\ge (1-2q_\Delta)\bigl(b(p)-b(p_\Delta)\bigr)
$$
on this interval. The coefficient exceeds $0.745$. A rounded rate can miss the exact onset even when it gives good savings slightly farther away.

### Recognizing the tie

A useful way to find the boundary is to look for a tie. Within $0.15895\le p\le0.16011$, [`binary_cutoff_iff`](../Rati/Condensation/ParityBinaryThreshold.lean) singles out $p_2$ by two conditions.

* No common binary bias saves anything.
* Some common binary bias has a minimizing record with a label of probability at least $\exp(-h(p))$.

The second condition picks out a different solution from the gate. The gate's larger atom has probability $(1+p)/2<0.59$ throughout the bracket.

### Why the saving persists

A quantitative statement holds even for a **fixed pair of arbitrary finite laws**. Suppose $D_{\mu,\nu}(p)<b(p)$. For $p\le q\le0.16011$, [`fixed_saving_growth`](../Rati/Condensation/ParityRiseFixed.lean) gives
$$
b(q)-D_{\mu,\nu}(q)
\ \ge\ b(p)-D_{\mu,\nu}(p)+\frac{b(q)-b(p)}{20}.
$$
The cap matters. Every fixed finite pair [eventually stops helping](PARITY_SIZE.md) close enough to independence.

Here is the key estimate. Take the shared record $S$ of a model meeting the gate budget with a label of mass at least $\exp(-h(p))$. Every strict improvement has such a label. Put $A_p=H_p(S\mid X)$ and let
$$
T_X=\mathbb E_p[\mathbf 1_{\{B=C\}}(-\log P_p(S\mid X))]
$$
be the part of $A_p$ paid on agreements of the two parity bits. This includes their probability weight. Then **$T_X>0.08$ nats**, and the same holds for $Y$.

1. [Concentration](../Rati/Condensation/ParityRiseRange.lean) gives $H_p(S)\le0.62$ and a label of mass at least $0.69$. Merge all other labels for the indicator of a rare event. Use the two [flag widths](PARITY_SOLUTION.md) at conditional rare probability $0.545$.
2. On agreeing bits in an unmarked row, [a binary cross-entropy bound](../Rati/Condensation/ParityRiseCharge.lean) pays two different amounts for a rare outcome according to whether the column is marked. Marked columns of width $y$ can take at most a fraction $2y$ of agreements in a row. This gives an [extra term in the joint bound](../Rati/Condensation/ParityRisePayment.lean). If $T_X\le0.08$, the three budgets are inconsistent. Lean checks [70 rectangles](../Rati/Condensation/ParityRiseCover.lean) using [rational inequalities at their corners](../Rati/Condensation/ParityRiseBox.lean). [The optional price search](../tools/parity_rise.py) only proposes numbers.
3. [Reveal a seed](../Rati/Condensation/ParityRiseExtension.lean) to $Y$ to make a deterministic table. This preserves the entire law of $(S,X,\mathbf 1_{\{B=C\}})$, and the cost can only decrease. Reverse the roles for $T_Y$. These two auxiliary tables need never coincide.
4. [Change the noise](../Rati/Condensation/ParityRiseMove.lean) to $q$, preserving the conditional distribution of the extension given each pair of reports. The old conditional surprise bounds the new conditional entropy,
$$
A_q-A_p\le\frac{q-p}{p}\left(A_p-\frac{T_X}{1-p}\right)\le0.786(q-p).
$$
The same holds for the other singleton. Entropy of $S$ falls by at most $0.74(q-p)$, and the mutual information of the reports falls by at least $1.656(q-p)$. Consequently the joint cost grows by at most $0.656(q-p)$. The [whole objective](../Rati/Condensation/ParityRiseTransfer.lean) grows by at most $19/20$ of the gate-budget increase.

Finally, take $p_2$ to be the infimum of the improving set. Continuity precludes a strict saving there. [Compactness](../Rati/Condensation/ParityBinaryEdge.lean) gives the frequent tie. A limiting bias with only one atom would then give a saving a little later with no randomness in either mask, contradicting the parity converse. Thus one positive binary law and one encoder work from $p_2$ through $0.16011$, with strict improvement after $p_2$. The ordered tests already work throughout the rest of the interval up to independence.

All theorem names here are in `Rati.Condensation.NoisyParity.Masks` or its indicated subnamespaces. The [examples](../examples/Condensation.lean) distinguish the fixed-law test, the growth bound and the common threshold for ordered tests and arbitrary shared records. Run `lake build examples.CondensationAudit` for the proofs and axiom check.
