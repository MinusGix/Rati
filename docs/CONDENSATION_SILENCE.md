# How long does silence remain optimal?

A constant shared label costs $kI$ nats on $k$ independent pairs of noisy parities, with $I=\log 2-h(p)$. For nearly independent reports the private records alone can be optimal for many lengths. Eventually it pays to tell the other reader about a rare event.

At $p=0.499$, [Lean proves these cutoffs for every length](../Rati/Condensation/ParityWordExample.lean). The two readers' masks are independent of each other and of the source.

| Mask available to each reader | Probability of a particular report | First strict improvement over silence |
| --- | --- | ---: |
| None | $2^{-k}$ | 19 |
| One fair bit for the whole word | $2^{-k-1}$ | 18 |
| One fair bit per position | $2^{-2k}$ | 10 |

The encoder sees both reports. A reader with both its private record and the shared label always recovers its entire report, including its mask. The lower bounds allow extra finite randomness hidden from both readers. The upper bounds use a deterministic announcement.

The benchmark matters. These comparisons keep the mask law fixed or specify its growth. With **optimized** independent masks the one-pair problem already has a solution cheaper than silence at this noise. [Two pairs](CONDENSATION_TWO.md) improve on that stronger benchmark in cost and prediction. The [many-pair limit](CONDENSATION_BLOCKS.md) is the same for all the mask choices here.

## A test with one scalar

Let $a$ be the smallest probability of any atom of either mask. Use $a=1$ without masks. Define
$$
m=2^{-k}a,\qquad z=\frac{kI}{m}+\log m .
$$
The probability $m$ is that of the rarest complete report. If $z\ge1$, flagging just that report beats silence. When $z$ falls below 1 by more than an explicit error, silence is optimal. These implications leave the following [finite interval](../Rati/Condensation/ParityWordRare.lean), with $u=\sqrt{2k h(m)}$,
$$
1-\underbrace{\left[m+(1-\log m)(\sqrt u+u+3h(m))\right]}_{\text{width}}\ \le z<1 .
$$
The interval is a bound on what this test leaves undecided. The [direct test below](#two-finite-tests) is often stronger for small lengths.

**An integer rule for fixed mask laws.** Start at $k=1$ and find the first $j$ where $z\ge1$. When $j\ge18$, the true cutoff is [either $j-1$ or $j$](../Rati/Condensation/ParityWordNext.lean). The same rule applies to unmasked words. There is a [unique first length](../Rati/Condensation/ParityWordFirst.lean) at which the optimum strictly improves. All longer words improve too.

**A sharp asymptotic threshold.** The width times $k^d$ tends to zero for every fixed natural $d$, [uniformly over all the private mask laws](../Rati/Condensation/ParityWordUniform.lean). It also shrinks at a fixed positive length as $a$ goes to zero. The calculation allows the noise and both alphabets to change with the length. Without masks the normalized variable becomes $k(2^k I-\log 2)$. If it converges to a number below 1, eventually silence wins. If the limit exceeds 1, eventually an announcement wins. Equivalently the interval in information per pair sits at
$$
 I=2^{-k}\left(\log 2+\frac1k\right)
$$
with a possible downward correction at most $2^{-k}\,\text{width}/k$. The [limit theorem](../Rati/Condensation/ParityWordTransition.lean) allows a different source at every length. Convergence to 1 itself does not classify all such sequences.

For $b$ fair private bits per reader, substitute $m=2^{-(k+b)}$. This is why a bit of private randomness and an extra position can have similar effects on the onset. Only the extra position increases the information budget $kI$.

## Two finite tests

Set $K=(2(1-p))^k$. This is the maximum ratio of joint word probability to the product of the marginal probabilities. [Repetition multiplies these ratios and independent masks leave the ratio unchanged](../Rati/Condensation/WordDensity.lean).

1. If $K(1+3h(m))\,kI<h(m)(1-\sqrt{K-1})$, every shared record at or below the silence budget is constant.
2. If $h(m)\le kI$, the rarest report gives a strict improvement.

These are sufficient conditions. The first follows from a [general criterion on finite reports](../Rati/Condensation/SilenceCriterion.lean). For the second, announce the event $F$ of the selected report at one reader. The announcing reader already knows $F$. The other learns something about its own word, because complete agreement with the selected word is more likely than under independence. The cost is $kI-I(F;\text{other report})<kI$. This explains why equality in the second test suffices. See [the one-report lemma](../Rati/Condensation/SingleAnnouncement.lean), [unmasked words](../Rati/Condensation/ParityWordSilence.lean) and [words with masks](../Rati/Condensation/ParityWordMask.lean).

## What forces an announcement to cost so much?

This argument applies to any finite pair $X,Y$ whose joint probabilities are at most $K$ times the independent probabilities. Let $T=I(X;Y)$, and let $S$ be a nonconstant shared record of cost at most $T$. The [three excesses](CONDENSATION_FRONTIERS.md#why-the-optimum-changes-shape) imply
$$
 H(S\mid X)+H(S\mid Y)\le H(S)\le3T .
$$
Take the most frequent label $s$. Its complement has probability $\delta\le H(S)\le3T$.

* **At least one reader can often rule out $s$.** For some outcome the product of the two readers' posterior probabilities of $s$ is at most $K-1$. This [posterior bound](../Rati/Condensation/SilentLabel.lean) uses $\log t\le t-1$ and the [product expectation inequality](../Rati/Condensation/DensityBound.lean). One reader therefore has a report where the probability of $s$ is at most $\sqrt{K-1}$.
* **The other reader must pay.** That report occurs with probability at least $m$. The lower bound on binary entropy obtained by joining $(0,0),(m,h(m)),(1,0)$ by straight segments gives the other reader a [conditional entropy cost](../Rati/Condensation/SilentRow.lean) of at least $h(m)((1-\sqrt{K-1})/K-\delta)$. Inserting $\delta\le3T$ gives the first test.
* **A true length cutoff follows from refinement.** Refining each observation can only increase the [total saving over silence](../Rati/Condensation/SavingRefinement.lean). Old messages remain available, both individual conditional costs can only fall, and mutual information can only rise. Dropping an extra position recovers the shorter reports, so the [total saving is monotone in length](../Rati/Condensation/SavingWords.lean). The saving per position need not follow from this argument.

For the normalized test, [bound the excess density ratio](../Rati/Condensation/ParityWordThreshold.lean) using $(1-2p)^2\le2I$ and use $m(1-\log m-m)\le h(m)\le m(1-\log m)$. This [last estimate](../Rati/Condensation/ParityWordBand.lean) supplies the constant 1.

The results locate the first improvement. They leave the exact finite optimum after silence and the entire intermediate interval of the general test open. No monotonicity in noise at a fixed length is assumed.
