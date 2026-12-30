# Can the unknown law force a square-root storage penalty?

**No, for the unrestricted two-reader archive on any fixed finite alphabet.** Let $r(P)$ be the [least long-run excess per record](CONDENSATION_BLOCKS.md#the-many-pair-limit) for a designer who knows the source. Write $V_n(P)$ for the largest of the three total entropy excesses paid by the archive. One deterministic sequence of files satisfies

$$
\lim_{n\to\infty}\ \sup_P \frac{V_n(P)-nr(P)}{\sqrt n}=0.
$$

The source may change with $n$, lose letters entirely or put arbitrarily small positive mass on them. The two labs recover their actual words losslessly with their private files. The public file still [retains the full statistical experiment](CONDENSATION_UNIVERSAL.md) about the unknown joint law. Hidden refinements of the visible letters are allowed.

[`adaptive_archive`](../Rati/Condensation/UniformArchive.lean) and the [Lean example](../examples/Condensation.lean) make three promises for the same tables.

| What is fixed | What the bound gives |
| --- | --- |
| Alphabet and length | An [explicit finite upper bound](CONDENSATION_UNIVERSAL.md#what-the-labs-pay) for all laws |
| Alphabet and any $\varepsilon>0$ | A single threshold after which **every** law costs at most $\varepsilon\sqrt n$ extra nats |
| One source law $P$ | At most [$(d^2+4d+1)\log(n+1)+C_P$](CONDENSATION_ADAPTATION.md) extra nats for every $n\ge 1$, where $d$ counts visible letters |

The second promise uses compactness. It gives no numerical threshold. A uniform logarithmic theorem would be stronger. In the [instrument problem](CONDENSATION_DESIGN.md) an additional reference must be served at the actual marked position. Only the unrestricted case is claimed here.

## Where decision theory enters

The archive can fit a code to each histogram and send the histogram for logarithmic cost. The delicate term is the difference between the true optimum and the expected optimum for the empirical law. Even if three separate estimates have small bias, taking their maximum inside the expectation can favor whichever fluctuated upward. The proof studies the [whole family of weighted experiment prices](CONDENSATION_WEIGHTS.md).

Use $P$ for a positive reference law and $R$ for any law on its alphabet. Let

$$
D_2(R,P)=\sum_z\frac{(R(z)-P(z))^2}{P(z)}
$$

denote the chi-squared discrepancy. A *score* is a function $\ell$ of one letter. The following facts explain the proof.

1. **Each comparison has a score.** Choose weights attaining the worst-bill price at $R$. Use an optimal weighted experiment at $P$ to get a linear estimate. It satisfies $r(R)\le\mathbb E_R\ell+D_2(R,P)$, $\mathbb E_P\ell\le r(P)$ and $|\ell(z)|\le 3|\log P(z)|$. Different $R$ can select different weights.
2. **The same score bounds the price from below locally.** If $Q\le 2P$ coordinatewise then $2P-Q$ is a law, and mixing it equally with $Q$ recovers $P$. The [information bound for this mixture](../Rati/Condensation/FittingReflection.lean) gives $\mathbb E_Q\ell\le r(Q)+3D_2(Q,P)$. Both [comparison estimates](../Rati/Condensation/FittingEnvelope.lean) hold also with an arbitrary reference instrument.
3. **At the optimum all such scores agree.** The [pinning construction](CONDENSATION_ADAPTATION.md#why-the-first-order-fluctuations-cancel) gives a score $g$ with a quadratic upper estimate on the support of $P$. Suppose $\mathbb E_P\ell=r(P)$. Set $b=\ell-g$ and tilt the probabilities to $Q(z)=P(z)(1+s b(z))$ for small $s>0$. The mean of $b$ changes by $s\mathbb E_P b^2$ and the discrepancy is only $s^2\mathbb E_P b^2$. The two estimates [force $\mathbb E_P b^2=0$](../Rati/Condensation/FittingContact.lean). The optimal experiments themselves can differ.

## Why the result survives disappearing letters

It would be enough to bound the quadratic constant in step 3 independently of $P$. The proof uses a weaker consequence of uniqueness.

For every $\eta>0$ there is one $\delta>0$ such that, for **every** positive reference law,

$$
r(P)-\mathbb E_P\ell\le\delta
\quad\Longrightarrow\quad
\mathbb E_P(\ell-g)^2\le\eta^2.
$$

If this failed, take a sequence of counterexamples with gaps tending to zero. Extract limits of the laws and of the scores scaled by $\sqrt{P(z)}$. On a disappearing letter the [scaled score tends to zero](../Rati/Condensation/FittingScale.lean) because $\sqrt p|\log p|\to0$. On every surviving letter [the limit touches the price](../Rati/Condensation/FittingIdentification.lean). Step 3 applies on that smaller support. The two scaled vectors have the same limit, contradicting separation in mean square. This is [`uniform_alignment`](../Rati/Condensation/FittingCompact.lean).

For near-optimal weights, Cauchy–Schwarz now bounds the effect of switching scores by $\eta\sqrt{D_2}$. For the other weights the fixed gap $\delta$ pays for the switch up to a quadratic error. [`uniform_remainder`](../Rati/Condensation/FittingRemainder.lean) yields one $B_\eta$ with

$$
r(R)\le \mathbb E_R g + \eta\sqrt{D_2(R,P)}+B_\eta D_2(R,P).
$$

For iid data, $\mathbb E\widehat P=P$ and $n\mathbb E D_2(\widehat P,P)=|\operatorname{supp}P|-1$. [Averaging](../Rati/Condensation/FittingMean.lean) makes the first-order coefficient arbitrarily small. [Passing to the limit](../Rati/Condensation/UniformFitting.lean) includes samples from hidden refinements. The coding fee is logarithmic and can be absorbed in any positive multiple of $\sqrt n$ for long enough words.

## What fluctuates in a sample?

For a fixed source law the score $g_P$ predicts the random empirical optimum itself. [`linear_pointwise` and `linear_uniform`](../Rati/Condensation/RateScore.lean) prove

$$
\mathbb E_P\left|n r(\widehat P)-\sum_{k=1}^n g_P(Z_k)\right|
\le \varepsilon\sqrt n+C_\varepsilon
$$

uniformly in positive laws on the given alphabet, and a constant bound $C_P$ at each fixed law. The absolute value is **inside** the expectation. The sum has mean $nr(P)$, and its fluctuations can be much larger than the approximation error. This comparison concerns the fitted optimum. It makes no claim that a particular encoded word has length equal to the displayed sum.

## When the scores disagree

For an arbitrary instrument there is a [converse for the empirical price](CONDENSATION_CRITERION.md). If the uniform improvement fails for the bias, a single fixed law forces square-root upward bias. Full disclosure illustrates why this does not imply the same lower bound for storage.

## The quantitative question

A sufficient next step would be a bound on the mean squared score difference in terms of the price gap. For example, a uniform bound linear in the gap would absorb the switching term into a constant times $D_2$ by completing a square. That would give bounded total bias and a logarithmic archive uniformly over all laws. The compactness proof gives the vanishing of the difference without that rate.
