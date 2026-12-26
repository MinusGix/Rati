# Independent private masks can lower the noisy-parity optimum

**The optimum changes even if both masks stay binary.** At flip probability $p=0.17$, the [fair binary experiment](NOISY_PARITY.md) has minimum worst excess $0.227943107$ nats. Give the two readers independent masks with probability $1/8$ of heads. Share a single bit that says whether the left parity is one **and** its mask came up heads. Keeping the full reports in their private slots gives worst excess $0.221524364$ nats. This beats every model for the original reports, including models with hidden randomness.

The same construction works with **uniform** masks on eight values. Mark one left value and use it in place of heads. The right mask can have any independent finite law. [Lean proves the strict comparison](../Rati/Condensation/ParityEighth.lean) throughout $0.17\le p\le0.18$, on both sides of the old crossover. The displayed decimals are rounded.

**The [sharp threshold](PARITY_THRESHOLD.md) is $0.15895568287411<p_\star<0.15895568287412$.** At and below $p_\star$ the original minimum survives for all finite independent masks. Above it, allowing both readers to mark values and sharing one of three labels can help. [Lean proves](../Rati/Condensation/ParitySolution.lean) both directions for all finite independent masks and extensions. The [proof guide](PARITY_SOLUTION.md) explains how the middle interval is checked.

Here $h$ is binary entropy in nats. In every case both reports must be decoded exactly. We minimize the maximum additive score excess over the left, right and joint blocks.

| Flip probability | What Lean proves |
|---|---|
| $0<p\le p_\star$ | For **every** pair of finite independent masks, the [exact minimum](PARITY_SOLUTION.md) is $h(p)/2$ |
| $0<p<1/2$ | Some [three-label priority rule](../Rati/Condensation/ParityPriorityBound.lean) improves the minimum exactly when $p>p_\star$ |
| $0<p<1/2$ | [Arbitrary local flag tests](PARITY_PINNING.md#which-bit-should-the-readers-flag) cannot improve on priority at a pin or beat AND below the crossing |
| $p_\star\le p<1/2$ | [Equal pairwise information](PARITY_PINNING.md) determines the unique optimal mark probabilities for a fixed priority order |
| $p_\star<p<1/2$ | [Two biased bits suffice](../Rati/Condensation/ParityImprovement.lean). So do independent uniform masks of any sufficiently large common size |
| Just above $p_\star$ | [Exactly the fixed pairs supplying the two crossing rates](PARITY_ONSET.md) can help immediately. Every common binary bias still gives the old minimum on one nonzero interval |
| $p_2<p<1/2$, with $p_\star<p_2\le p_\Delta$ | [Exactly the improving interval](PARITY_ONSET.md#all-shared-records) for a common binary bias with arbitrary shared records |
| $p_\star<p\le0.17$ | A [single fixed ternary law](../Rati/Condensation/ParityPriorityBound.lean) works for both readers throughout this interval |
| $0.17\le p\le0.18$ | The **same** left event of probability $1/8$ beats the fair binary minimum for any independent right mask |
| $p_\Delta<p<1/2$, with $p_\Delta\approx0.160109565$ | [Two independent copies of one biased bit](PARITY_ONSET.md#one-inverse-for-a-common-binary-law) suffice. This threshold is sharp for all ordered pairs of local Boolean tests |
| $3/10\le p<1/2$ | [The pin is exact](PARITY_EXACT_FLAGS.md) and [all ties are classified](PARITY_EXACT_FLAGS.md#all-ties). The smallest common mask alphabet has three values |
| $31/64\le p<1/2$ | [The least useful uniform size](PARITY_SIZE.md) is one of two consecutive integers. Lean gives seven exact examples. Every fixed finite pair eventually stops helping |
| $31/64\le p<1/2$ | [Identical binary masks](PARITY_HIGH_NOISE.md) achieve the unrestricted saving up to an explicit $O(I\rho^2)$ error, where $\rho(1-\log\rho)=I$ |
| $0<p<1/2$ | [At most three values per mask attain the optimum](../Rati/Condensation/ParityMaskMinimum.lean). It exceeds [half the fair binary minimum](#a-bound-that-depends-only-on-the-flip-probability) |

The rest of this note treats the one-sided construction and bounds valid for any shared variable. At every noise level the original minimum remains exact in the class where the masks tell us nothing extra about the shared label once both parities are known.

A [separate-message variant](PARITY_PARALLEL.md) requires the full transcript of two local messages. Its unmasked benchmark is higher, and the onset moves to $0.089119332\ldots$. The [fixed-law test](PARITY_PARALLEL.md#holding-the-laws-fixed) in that model only needs the smallest atom to decide whether a strict saving is ever possible.

## Why the left reader pays zero

Let $B$ be a fair bit and flip it independently with probability $0<p<1/2$ to obtain $C$. Take finite masks $U,V$ independent of each other and of $(B,C)$. The reports are

$$
X=(B,U),\qquad Y=(C,V).
$$

With binary masks the original report $(U,U\oplus B)$ is an invertible recoding of $X$. We work on positive support. The two mask alphabets and their probabilities may differ. The mutual information stays $I=I(X;Y)=I(B;C)=L-h(p)$, where $L=\log 2$ and $h$ is binary entropy in nats.

Choose an event $A$ of the left mask with probability $q$. Share

$$
S=\mathbf 1\{B=1,\ U\in A\}.
$$

The left reader knows $S$ from its own report. Using an independent hidden coin of the same bias in place of the observed event would leave $H(S\mid X)=h(q)/2$. The original theorem already allows that hidden coin. Changing the observed mask changes the report law itself.

The right reader sees conditional probabilities $pq$ and $(1-p)q$ for $S=1$ according to $C$. Overall $\Pr(S=1)=q/2$. By the [two-reader score formula](NOISY_PARITY.md#1-reduction-to-one-shared-variable), the excesses with raw private reports are

| Block | Excess | $p=0.17,\ q=1/8$ |
|---|---|---:|
| Left | $0$ | 0 |
| Right | $b(p,q)=\tfrac12[h(pq)+h((1-p)q)]$ | 0.218055055 |
| Joint | $I+b(p,q)-h(q/2)$ | 0.221524364 |

[ParityMasks](../Rati/Condensation/ParityMasks.lean) proves the report law, mutual information and exact formula in `flag_cost`. Both reports decode exactly. For $q<1$ the shared bit can say zero on both $(B,C)=(0,0)$ and $(1,1)$, so the agreement-preserving lower bound does not apply.

## When does a single left flag suffice?

Write $T=\min\{h(p)/2,I\}$ for the fair binary minimum. For every $0<q\le1$, strict concavity at the two distinct conditional probabilities gives

$$
b(p,q)<h(q/2).
$$

Thus the joint cost is always strictly below $I$. The drop is exactly $I(S;Y)$. When $T=I$, choose $q$ small enough that $h(q/2)\le I$. Then the right cost also lies strictly below $T$.

* [ParityDisclosure](../Rati/Condensation/ParityDisclosure.lean) proves this criterion in `improves_of_small`. The intermediate value theorem gives a bias with $h(q/2)=I$, balancing the right and joint costs. Two independent copies of this binary law suffice. For each fixed $p$ in this regime, `large_alphabet` gives a support size beyond which **every** choice of left weights works. At least one atom is small enough.
* [ParityEighth](../Rati/Condensation/ParityEighth.lean) proves that $q=1/8$ also works on an interval that extends into the AND/OR regime. Combining the two arguments, `exists_binary` gives an improving pair of identically distributed independent binary masks for **each** $0.17\le p<1/2$. The bias can depend on $p$. [Equal marks](PARITY_ONSET.md#one-inverse-for-a-common-binary-law) extend the interval down to $p_\Delta$ with a strict inequality at the lower end.

For the fixed interval, $h(p)$ increases with $p$, and $b(p,1/8)$ increases as its two arguments move closer together with fixed sum. The Lean proof bounds the endpoints by comparing rational powers. It uses

$$
\frac{197L}{300}<h(0.17),\qquad h(0.18)<\frac{273L}{400},\qquad
\frac L3<h(1/16),\qquad b(0.18,1/8)<\frac{127L}{400}.
$$

These bounds put $b$ below both terms of $T$ and give $L+b-h(1/16)<3h(p)/2$. Together with strict concavity, this puts the joint cost below both terms as well.

## Why the old minimum survives at low noise

[ParityLowNoise](../Rati/Condensation/ParityLowNoise.lean) proves `low_noise_minimum` for arbitrary finite extensions and exactly decodable records. When $h(p)\le L/2$, the minimum equals $h(p)/2$. In particular the [original example](../examples/Condensation.lean) at $p=0.046$ keeps its optimum even if both masks change.

Put $a=H(S\mid X)$ and $b=H(S\mid Y)$. Sharing $S$ with raw private reports saves

$$
G=H(S)-a-b
$$

on the joint block compared with sharing a constant. So an improvement requires $a+b<h(p)$ and $I-G<h(p)/2$ simultaneously. The [two-reader reduction](../Rati/Condensation/TwoReader.lean) justifies these necessary conditions even when the private slots are arbitrary.

The key reduction is [theorem `gain_le`](../Rati/Condensation/ParityExpansion.lean). To prove $G\le\mathbb E[g(S)]$, it suffices to check that inequality for each deterministic assignment of the realized labels to the four outcomes $(B,C)$. Indeed, on adding an independent coordinate $K$ to one report, the gain is at most the average of the gains with $K$ fixed. The other reader's conditional entropy increases over its section average by at least $I(S;K)$. The same argument [handles hidden randomness](#a-bound-that-depends-only-on-the-flip-probability).

[ParityConcentration](../Rati/Condensation/ParityConcentration.lean) uses the reduction twice.

1. **Small costs force a common label.** Suppose every realized value $z$ has $-\log\Pr(S=z)\ge h(p)$. Use $g(z)=-\log\Pr(S=z)-h(p)$. A constant assignment earns zero gain. A nonconstant assignment changes along at least two edges of the parity square, so its two costs sum to at least $h(p)$. Its entropy is at most its cross entropy under the overall label law. Thus $G\le H(S)-h(p)$, contradicting $a+b<h(p)$. Some $z$ therefore has mass greater than $e^{-h(p)}\ge1/\sqrt{2}>2/3$.
2. **A common label limits the saving.** Write $t=\Pr(S\ne z)$. An assignment giving $z$ to both agreements has nonpositive gain. It can only distinguish the two disagreement cells, each of mass $p/2$ and each costing $h(p)$ across its incident edges if marked. Every other assignment omits $z$ on at least one cell of mass $(1-p)/2$, and gains at most $I$. Use $g(s)=2I\,\mathbf 1\{s\ne z\}/(1-p)$ to get $G\le 2It/(1-p)$.

Now $h(p)\le L/2$ implies $p<1/9$, so $G\le9It/4$. In fact $t<2/9$. Otherwise $2/9\le t\le1/3$ and concavity gives

$$
H(S)\ge h(t)\ge L(1/2+9t/8)\ge h(p)+9It/4.
$$

The middle bound uses $h(2/9)\ge3L/4$ and $h(1/3)\ge7L/8$. This would force $a+b=H(S)-G\ge h(p)$. Hence $G<I/2$ and the joint excess exceeds $I/2\ge h(p)/2$. No model can improve on AND.

## A sharp bound per exceptional outcome

The preceding argument prices an exception at $2I/(1-p)$. For any chosen label $z$ let $m=\Pr(S\ne z)$. The **best possible constant** for the full class of finite independent masks and extensions is

$$
\boxed{\quad G\le K(p)m,\qquad
K(p)=\max\left\{2I,\frac{h((1-p)/2)-h(p)}{(1-p)/2}\right\}.\quad}
$$

Fix the two masks and the seed. On this square write $m_f$ for the exceptional probability. If $m_f\ge1/2$, the report information $I$ suffices. If both agreements give $z$, the gain is nonpositive. In the remaining case the exceptional set contains one agreement and nothing else. Adding even one disagreement would bring its mass to $1/2$. So the entropy is $h((1-p)/2)$ and the two changed edges cost $h(p)$ together. Average using `gain_le`. The two coefficients are attained by transmitting one bit and announcing a single agreement, respectively. See [ParityGainRate](../Rati/Condensation/ParityGainRate.lean), `gain_rate` and `square_rate_iff`.

This extends the unrestricted converse to **$p\le0.115$**, including ties. Here is how the bound enters. For $0.11\le p\le0.30$ write $H=h(p)$ and $T=2V$ for twice the [pinned score](PARITY_PINNING.md). A candidate costing at most $V$ and having a [frequent label](PARITY_EQUALITY.md#why-the-gate-is-forced) must satisfy

$$
I-T/2\le G\le (1.46-2H)m,\qquad
h(m)\le H(S)\le T+(1.46-2H)m.
$$

For the price estimate, $h((1-p)/2)\le L-p^2/2$ by the quadratic information bound. Also $L\le0.73(1-p)+pH+p^2/2$. To see this, bound $H$ below by $0.13+1.96p$ up to $0.14$ and by $0.224+1.28p$ thereafter. Concavity verifies each line at its endpoints. Complete a square on each interval.

* Throughout this range, $T\le\min(H,0.438)$ by the [peak theorem](PARITY_PEAK.md). Frequency gives $m\le0.356$. The second inequality forces $m<0.31$, since $h(m)>0.438+0.584m$ on $[0.31,0.356]$.
* Through $p=0.115$, $T\le H\le0.357$. The first inequality forces $m\ge0.211$. But $h(m)>0.357+0.746m$ throughout $[0.211,0.356]$, contradicting the second inequality.

[ParityGainWindow](../Rati/Condensation/ParityGainWindow.lean) verifies the endpoint estimates using rational logarithm bounds. The [classification](../Rati/Condensation/ParityFlagReduction.lean) now follows from `TiesOnFour.of_small` because every remaining optimizer has [the agreement gate form](PARITY_EQUALITY.md#why-the-gate-is-forced). The [two-variable bound](PARITY_FLAG_BOUND.md) uses the same mass estimate to reach $p=0.157$. The actual change of optimizer occurs at $p_\star$.

## A converse that accounts for mask information

Allow an arbitrary finite extension preserving the full report law. Let $W$ be the worst excess of **any** exactly decodable model, with shared label $S$. Measure what each reader learns about $S$ from its mask beyond its own parity by

$$
d_X=H(S\mid B)-H(S\mid X),\qquad d_Y=H(S\mid C)-H(S\mid Y).
$$

Both are nonnegative. [ParityMaskBound](../Rati/Condensation/ParityMaskBound.lean) proves

$$
\boxed{T\le W+d_X+d_Y.}
$$

Here is the argument. With raw private reports put $a=H(S\mid X)$, $b=H(S\mid Y)$, $c=I+a+b-H(S)$. Each is at most $W$ by exact decoding. Hiding the two masks changes these three costs to $a+d_X$, $b+d_Y$ and $c+d_X+d_Y$. Their maximum is at least $T$ by [ParityProjection](../Rati/Condensation/ParityProjection.lean). It keeps the law of $(B,C,S)$ and attaches fresh fair mask bits independent of the entire extension, so the [original unrestricted converse](../Rati/Condensation/ParityConverse.lean) applies. At equality that converse forces $S$ to be determined by $(B,C)$.

Write $e=H(S\mid B,C)$ and $r=H(S\mid X,Y)$. The two inequalities in `mask_bounds` are

$$
d_X+d_Y\le e-r,\qquad e+r\le a+b.
$$

The first has slack $I(X;Y\mid S)-I(B;C\mid S)\ge0$, since each report reveals its parity and $I(X;Y)=I(B;C)$. For the second, $U,V$ are independent given $(B,C)$. Entropy submodularity gives

$$
e+r\le H(S\mid X,C)+H(S\mid B,Y)\le a+b.
$$

Equality in the boxed bound forces $e=0$ and hence $d_X+d_Y=0$. In fact, `corrected_eq_iff` says that equality holds exactly when $W=T$ and $S$ is a function of $(B,C)$. **Any positive saving $T-W$ is strictly less than $d_X+d_Y$.**

**Exact surviving case.** If $e=r$, observing the masks together gives no extra information about $S$ once both parities are known. Then $T\le W$ even with hidden randomness. A parity-only AND or constant attains $T$ for every mask law. See `lower_of_no_information`, `lower_of_bits` and `attainable`.

## A bound that depends only on the flip probability

Set $h=h(p)$ for this section. For every pair of finite independent mask laws, every finite extension and every exactly decodable model, [theorems `harmonic_lt` and `half_lt`](../Rati/Condensation/ParityMaskBound.lean) give

$$
\boxed{\frac{T}{2}\le \frac{hI}{h+2I}<W.}
$$

The key estimate is $hH(S)\le L(a+b)$, with strict inequality if $0<H(S)<L$. It holds for every shared label, including randomized labels with arbitrary alphabets.

1. **Start with the [four parity outcomes](../Rati/Condensation/ParitySquare.lean).** For a deterministic label, a row contributes $h/2$ to $H(S\mid B)$ if the two labels differ and zero otherwise. Columns give the same rule for $H(S\mid C)$. A nonconstant label changes along at least two edges of this square. Thus $a+b\ge h$ for nonconstant labels. This suffices up to $H(S)=L$. Above one bit, use $a+b\ge H(S)-I$ from nonnegativity of the joint excess.
2. **[Add one independent coordinate](../Rati/Condensation/ProductEntropy.lean) $K$ to the left report.** Apply the estimate for every fixed $K$ and average. The left entropy is already the average over sections. The right entropy exceeds its section average by $I(S;K\mid Y)\ge I(S;K)$ because $Y$ and $K$ are independent. Restoring $H(S)$ from $H(S\mid K)$ therefore adds at least $(L-h)I(S;K)$ to the slack. At equality $S$ is independent of $K$, so every section has the same entropy and the strict case survives. Repeat with the readers exchanged.
3. **[Include hidden randomness](../Rati/Condensation/IndependentSeed.lean).** A finite extension can be sampled by an independent random table. For each report pair sample a point of its fibre with the conditional law and read the entry indexed by the observed pair. First reveal this table to one reader, then hide it. Hiding it can only increase that reader's conditional entropy. [ParityExpansion](../Rati/Condensation/ParityExpansion.lean) combines the steps in `entropy_bound`.

Finally $c\le W$ and $a+b\le 2W$, so

$$
hI\le hW+hH(S)-h(a+b)\le hW+I(a+b)\le(h+2I)W.
$$

Equality would require either $H(S)=0$, giving $W\ge I$, or $H(S)\ge L$, giving $W\ge h/2$. Both exceed $hI/(h+2I)$. The lower bound is at least $T/2$ since its reciprocal is $1/I+1/(h/2)$.

**A minimum over all mask laws.** For each fixed $p$, [`optimum_attained` and `optimum_bounds`](../Rati/Condensation/ParityMaskMinimum.lean) show that a pair of masks with at most three values each realizes the best possible score and that it strictly exceeds $hI/(h+2I)$. The [compactness argument](PARITY_THRESHOLD.md#why-the-optimum-is-attained) rules out even a sequence of models approaching that bound.

**Optimizing the laws.** The [threshold proof](PARITY_THRESHOLD.md) determines when a better choice of masks first becomes possible. The [pinning formula](PARITY_PINNING.md) gives the exact minimum over mask laws for all $0<p<1/2$. The [same proof](PARITY_SOLUTION.md) gives [all equality cases and the event test for fixed laws](PARITY_EQUALITY.md). See also the [fixed fair binary case](NOISY_PARITY.md) and the [asymptotic saving over a constant](PARITY_HIGH_NOISE.md) as $p\to1/2$.

## Reproducing the comparison

The [Lean examples](../examples/Condensation.lean) compare the eight-value construction directly with an arbitrary model on the original reports. They also check the biased binary example, bound every positive saving, and show how a second mark allows strict improvement already at $p=0.16$. See [reproducing the threshold](PARITY_THRESHOLD.md#reproduction) for the three-label example and the unrestricted converse.

```sh
lake build Rati.Condensation.ParityLowNoise Rati.Condensation.ParityEighth examples/Condensation.lean
python3 -B examples/parity_masks.py
```

The [independent calculation](../examples/parity_masks.py) checks eight entropy inequalities and enumerates the full probability tables. It checks AND with unequal mask laws at $p=0.046$ and $p=0.11$, the flag with a one-value right mask, and a separate example at $p=1/4,\ q=1/32$. In the table, $U,V$ give the mask support sizes and $q$ is the marked probability. All comparisons use rational intervals before rounding. The Lean proofs use no numerical output from the script.
