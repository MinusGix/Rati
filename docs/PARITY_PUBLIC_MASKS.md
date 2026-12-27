# Who needs a private coin?

Give two people correlated bits and let them talk in public. Sometimes the best use of a second private coin is to ignore it. At other noise levels even two coins with the same bias cost more than two with different biases. The transitions occur at different points.

Let $B,C$ be fair bits with $\Pr[B\ne C]=p\in(0,1/2)$. The reports $X=(B,U)$ and $Y=(C,V)$ contain independent finite masks, independent also of the bits. All public messages stay in the transcript $S$. Either reader may start. Each has to recover its whole report from $S$ and its private record. A prediction below uses **only** $S$.

With raw private reports the three excesses are
$$
(A,B',J)=(H(S\mid X),H(S\mid Y),I(X;Y\mid S)).
$$
Price means the minimum possible maximum of these three numbers, in nats. The lower bounds allow arbitrary decodable private records, extensions, finite alphabets and any finite number of public turns. See the [nine-model comparison](PARITY_MODELS.md) for the joint encoders and the long-word limit.

## Three competing marks

Mark bit one when a private event of probability $q$ occurs. The public mark fires with probability $q/2$. Write
$$
s_p(q)=\frac{h(pq)+h((1-p)q)}2,\qquad I=\log 2-h(p)
$$
for the cost of that mark to the other reader and the initial dependence. Here $h$ is binary entropy. Use three widths.

| Width | How to find it | When the first mark misses |
|---|---|---|
| $Q$ | $s_p(Q)=(1-Q/2)h(p)$ | Ask for the entire second bit. |
| $m=2d$ | $h(d)=I$ with $d\in(0,1/2)$ | Stop. |
| $b$ | $s_p(b)=J_p(b,b)$ | Ask for an equal mark on the same bit. |

$J_p(q,r)$ is the dependence left after testing the first mark and then the second on a miss. Only the double miss contributes. The [ordered formula](PARITY_DIALOGUE.md#two-local-events-suffice) also gives the dependence for two simultaneous marks. On a hit, the first bit is already known.

$Q$ grows strictly with $p$. Both $b$ and $m$ shrink strictly. The full-reply price is $T=s_p(Q)$. Let $L$ be the [one-message price](PARITY_DIALOGUE.md#one-message-and-the-entropy-dual) and $P$ the [separate price](PARITY_PARALLEL.md). Then

| Private masks | Optimal first width | Optimal price |
|---|---:|---:|
| One active | $\min(Q,m)$ | $M=\min(T,L)$ |
| Two independent copies of one binary law | $\min(Q,b)$ | $C=\min(T,P)=\min(M,P)$ |

The equalities for prices are proved in [`OneMask.formula`](../Rati/Condensation/ParityInteractiveOneMaskValue.lean) and [`Copies.formula` and `choice`](../Rati/Condensation/ParityInteractiveCopiesValue.lean). In both rows two messages suffice. The second row allows the bias to be chosen for each $p$. The two readers see independent draws.

## One active mask

Give the first reader an arbitrary finite mask and the second just its bit. The [unique peak and switch](../Rati/Condensation/ParityInteractiveOneMaskSwitch.lean) occurs at $Q=m$, where
$$
0.108884312081055000 < p_M < 0.108884312081055005.
$$
There are exactly three possibilities up to relabeling and the choice of marked bit. The entries here are rounded at $p_M$ with $q\approx0.22235568$ and $t=M\approx0.30591156$.

| Reply | Optimal when | Excesses | Error on $B$ | Error on $C$ |
|---|---|---|---:|---:|
| Answer on a miss | $p\le p_M$ | $(t,t,0)$ | 9.68% | 1.21% |
| Stop | $p\ge p_M$ | $(0,t,t)$ | 38.88% | 41.30% |
| Answer on a hit | $p\ge p_M$ | $(qh(p)/2,t,t)$ | 38.88% | 40.09% |

The hit-only reply turns out to fit strictly inside the first budget. It leaves both binding costs unchanged. [The converse](../Rati/Condensation/ParityInteractiveOneMaskExact.lean) classifies every optimal partition. [The record theorem](../Rati/Condensation/ParityInteractiveOneMaskRecords.lean) rules out any extra private uncertainty beyond the shared record and the corresponding report. On a prescribed law, an event of exactly the stated width is necessary and sufficient with two turns. With only one turn, one also needs $p\ge p_M$.

### Why two columns suffice

A rectangular partition has one Cartesian product per transcript label. With just two columns each row is constant or reveals the column. Keep the flat labels. On every other row ask the same question, then let the second reader send the column. This [two-turn partition](../Rati/Condensation/TwoReaderBinary.lean) preserves the entire [posterior of the column](../Rati/Condensation/TwoReaderBinaryCosts.lean). It keeps $A$ and $J$ fixed and lowers $B'$ by exactly the entropy saved. A third turn could restore the original label. These facts hold for any finite law on the table.

That gives an [unequal-budget test](../Rati/Condensation/ParityInteractiveOneMaskRegion.lean) when the first law is free. Given $B'\le v$ for $v\ge0$, take the largest $q\in[0,1]$ with $s_p(q)\le v$. To test upper bounds on $(A,J)$, check just
$$
(0,I+s_p(q)-h(q/2))\qquad\text{and}\qquad ((1-q/2)h(p),0).
$$
At least one must fit. The hit-only reply explains why a test for feasibility alone misses some optimizers.

## Two copies of the same binary law

The [crossing](../Rati/Condensation/ParityInteractiveCopiesSwitch.lean) is earlier. At $Q=b$,
$$
0.099088836897359515 < p_C < 0.099088836897359519.
$$
Until this point asking for the full bit is optimal. From this point on, two equal marks are optimal. At the crossing both work with the same first message and the same two independent coins. The [certified mark and price](../Rati/Condensation/ParityInteractiveCopiesNumbers.lean) are about $0.20609715$ and $0.28978377$. The second reader answers on a miss in the following two examples.

| Reply on a miss at $p_C$ | Error on $B$ | Error on $C$ |
|---|---:|---:|
| Entire second bit | 8.89% | 1.02% |
| Equal mark | 33.35% | 33.35% |

These are [Bayes errors](../Rati/Condensation/ParityInteractiveCopiesForecast.lean). The second line has a common decision attaining both minima. Keeping both marks even when the first succeeds gives the same price.

There is a [stronger obstruction](../Rati/Condensation/ParityInteractiveCopiesMinimum.lean) for arbitrary finite laws. Strictly beating $C$ requires two **different** probabilities in $(0,1/2)$, one available as an event on each side. This is a necessary condition. If the two laws offer no such pair, they attain $C$ exactly when at least two turns are allowed and the following test passes.

* At or below $p_C$, either law must contain an event of probability $Q$.
* Above $p_C$, both must contain an event of probability $b$.

For copies of one binary law this pins the smaller face probability. The [proof](../Rati/Condensation/ParityInteractiveCopiesTrace.lean) follows a surviving transcript label. A cut excluding a small event on each bit at the same rate has to pay for the coin itself. Even [discounting that price](../Rati/Condensation/ParityInteractiveCopiesBounds.lean) by all prior exits cannot make it affordable. Once both sides have made a nonempty small cut, the second cannot be wider than the first. The dependence of the surviving rectangle forces the required event probabilities.

The [complete reply classification](PARITY_REPLIES.md) goes further. At $p_C$ there are 26 optimal transcript partitions on that very source, including both speaking orders. Three optional replies then disappear one at a time. The last one disappears just above $p=0.14460459\ldots$. The [best advance choice](PARITY_REPLIES.md#committing-before-the-task-is-known) depends on whether the observer knows the prior.

## One guess or two

The hit-only reply in the one-mask problem distinguishes a disagreement of probability $\delta=pq/2$. The separate decisions for the two bits disagree exactly there. Let $e_X,e_Y$ be the two Bayes errors with this reply. The complete lower boundary for **one deterministic guess** consists of
$$
(e_X,e_Y+\delta),\qquad(e_X+\delta,e_Y).
$$
Every other rule is at least as bad as one of these pairs in both coordinates. The second pair equalizes the two errors. The first has the same errors as stopping. Thus answering on a hit improves the minimum worst error while leaving the minimum sum unchanged.

The same conclusion about two corners applies to the [disagreement label of the joint binary encoder](../Rati/Condensation/ParityBinaryForecast.lean) with $\delta=pq^2/2$ when both rare faces must occur. The [common decision theorem](../Rati/Condensation/BinaryErrorFrontier.lean) evaluates any increasing objective at the two corners. For nonnegative weights $a,b$ the extra cost is $\min(a,b)\delta$. The theorem covers deterministic guesses. [Randomized guesses](../Rati/Condensation/RandomizedFrontier.lean) can interpolate between the corners. With two copies of a binary law there can be [four deterministic compromises](PARITY_REPLIES.md#a-common-prediction).

## Reproduce the checks

Run `lake build examples.CondensationAudit` for the [worked examples](../examples/Condensation.lean) and the logical dependency check. Run `python3 -B examples/parity_public_masks.py` for the [independent numerical check](../examples/parity_public_masks.py). It compares all 408 rectangular partitions of the four-by-two table and recursively enumerates the optimal public partitions of the four-by-four table for each sample bias. It checks every common binary guess on the proposed optimal transcripts.

The enumeration uses floating point. Lean proves the [number of optimal partitions](../Rati/Condensation/ParityInteractiveCopiesCount.lean) and the [number of distinct experiments](../Rati/Condensation/ParityInteractiveCopiesProfiles.lean) at every noise. With SciPy and NumPy installed, add `--lp` for independent checks of the [comparison and regret formulas](PARITY_REPLIES.md#reproduce-the-checks).
