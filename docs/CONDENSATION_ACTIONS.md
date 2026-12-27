# When does a third action help?

Suppose two encoders get the same optimal compression price and predict either reader's bit equally well. Would someone choosing a treatment, deciding whether to investigate, or making a forecast care which encoder they used?

Take two fair bits with disagreement probability $p=1/5$. At the [optimal limiting cost](CONDENSATION_BLOCKS.md) a public observer can see any randomized readout of the [reference bit](CONDENSATION_EXPERIMENTS.md#the-parity-result). Compare two such readouts.

* **Flip** the reference bit with probability $1/6$.
* **Erase** it with probability $1/3$, telling the observer when this happens.

Either one predicts either reader's bit with **70% accuracy**. The erasure can reproduce the flip exactly by filling each blank with a fair bit. Going in the other direction costs something. The largest gain from using the erasure is $1/18$ with two actions. With three it is $1/15$.

Here is a task achieving $1/15$. Award one point for guessing the common value on agreement, zero for a wrong answer, and $3/4$ for declining. On disagreement every action pays zero. The flipped bit earns $3/4$ conditional on agreement. The erasure earns $(2/3)(7/8)+(1/3)(3/4)=5/6$ there. The difference, multiplied by the agreement probability $4/5$, is $1/15$. A two-action test can use any bounded payoff table, even one unrelated to guessing, and still falls short.

## A sharp threshold

Keep the actual source prior. For two attainable public observations $K,L$ let $D_j$ be the largest improvement in optimal value from switching from $K$ to $L$, over reward tables in $[0,1]$ with $j$ actions. Let $D$ allow every finite action set. The direction matters. With $\delta$ denoting the [worst-row simulation error](LEARNING_COMPARISON.md#simulation-is-the-worst-decision-loss),
$$
D_2\ \le\ D_3=D\ \le\ (1-p)\delta(K,L)\ \le\ \max(1,2-3p)D_2.
$$

* For **$p\ge1/3$** all four quantities coincide. Two actions always suffice.
* For **$0<p<1/3$** there are equally accurate readouts with $D_2<D_3$. The multiplier $2-3p$ cannot be reduced even for those pairs.
* The largest **absolute** improvement from a third action is attained. It is
$$
\max_{K,L}(D_3-D_2)=\frac{[1-3p]_+^2}{8(2-3p)}.
$$

[`three` and `upper`](../Rati/Condensation/ParityPublicDecisions.lean), [`guarantee` and `high`](../Rati/Condensation/ParityPublicGuarantee.lean), [`low`](../Rati/Condensation/ParityPublicAccuracy.lean), [`sharp_ratio`](../Rati/Condensation/ParityPublicFactor.lean) and [`sharp_bonus`](../Rati/Condensation/ParityPublicSharp.lean) prove these statements. They concern the limiting experiment of the **whole public message and a uniformly sampled position**, conditional on that position's two bits. Independent private masks do not change the class of attainable observations. The [single-pair mask threshold](PARITY_ONSET.md) concerns a different question.

## Why two states are enough

Pick a coordinate uniformly, then flip its value with probability $q=p/[2(1-p)]$. This [generates the reference bit](../Rati/Condensation/ParityPublicBit.lean). Each readout has two agreement rows, for $00$ and $11$. The two disagreement rows are both the mean of those rows. Uniform simulation error therefore equals the error for the agreement rows alone. If the readouts of the reference bit are $G$ and $H$, then
$$
\delta(K,L)=(1-2q)\delta(G,H).
$$

At a fixed prior one must still account for the rewards on disagreements. Set $T=1-p$. The entire set of possible decision gains, **at any given number of actions**, equals that on the two agreement rows using the following unnormalized weights
$$
w_0+w_1=T,\qquad \tfrac12-p\le w_0,w_1\le\tfrac12.
$$
The [common-bit reduction](LEARNING_COMPARISON.md#many-states-seen-through-one-bit) supplies the proof. The two agreement states each contribute $T/2$. The disagreement states can shift up to $p/2$ between them. Combining smaller budgets cannot improve on this [exact band](../Rati/Condensation/ParityPublicBand.lean).

The useful guessing priors on the two agreement rows lie between $q$ and $1-q$. Outside that range even the unmodified bit cannot change which guess is better. The band permits every useful prior at full scale exactly when $T(1-q)\le1/2$, or $p\ge1/3$. Below that noise a single guess can be forced to scale down. A third action can combine two guesses at different odds while staying within both budgets.

## Computing the answer

Use only the agreement rows $P,Q$ of $K,L$. For prior $t$ on $00$ write $g(t)$ for the improvement in optimal guessing accuracy
$$
g(t)=\sum_y \min\{tP_0(y),(1-t)P_1(y)\}
     -\sum_z \min\{tQ_0(z),(1-t)Q_1(z)\}.
$$
Form the list of tie priors $t_y=P_1(y)/(P_0(y)+P_1(y))$, ignoring null columns. Include $0,1$ with gain zero. Write $l=(1/2-p)/T$, $h=(1/2)/T$.

1. **Uniform cost.** Take the largest $g(t_y)$ including the zero values. This is $\delta(K,L)$.
2. **Full gain.** Choose any maximizing knot and clip it to $[l,h]$. At that one point take the highest chord between two listed points $(t_y,g(t_y))$ and multiply its height by $T$. A knot itself is allowed. Even a point with zero gain can anchor the best chord.
3. **Two actions.** Add $l,h$ to the tie priors. Take the largest of zero and the numbers
$$
\frac{T g(t)}{\max\{1,2Tt,2T(1-t)\}}.
$$
Only $m+2$ tests are needed if $K$ has $m$ outputs. The two extra tests use the ends of the prior band.

[`compute_binary` and `compute_full`](../Rati/Condensation/ParityPublicCompute.lean) specialize the general [prior projection](../Rati/Learning/TwoStateProjection.lean) and [finite binary tests](../Rati/Learning/TwoStateBinaryBand.lean). Convexity of $g$ between reference knots explains why the target alphabet does not add tests. The highest chord as a function of the prior is concave, so clipping a highest knot finds its maximum on any interval.

## What attains the bounds?

Let $K$ flip with probability $u$, and $L$ erase with probability $2v$, where $0\le u,v\le1/2$. Put $R=1-2p$, $x=Ru$ and $a=(1-3p)/2$. The [full gain](../Rati/Condensation/ParityPublicFlip.lean) is $D=x(1-2v)$. The [binary optimum](../Rati/Condensation/ParityPublicFlipBinary.lean) is
$$
D_2=
\begin{cases}
\max\left\{D/[1+2(a-x)],\ x-2va\right\} & x\le a,\\
D & x>a.
\end{cases}
$$
For $0<u,v<1/2$ the separation is strict exactly when $x<a$.

**Equal accuracy.** Take $u=v$. Both predict either report with accuracy $1-p-Ru$. As $u$ tends to zero from above, $D/D_2$ tends to $\max(1,2-3p)$. Lean proves sharpness by constructing a violating pair for each proposed smaller factor.

**Largest absolute difference.** For $p<1/3$ choose $u=a/(2R)$ and $2v=a/(1+2a)$. The two candidates for $D_2$ tie. At $p=1/5$, this keeps the flip rate at $1/6$ and changes the erasure rate to $1/7$. The two-action gain is $1/14$ and the full gain is $3/35$, a difference of **$1/70$**. The erasure can still simulate the flip.

**Why no asymmetric pair improves it.** Shift $t$ to $s=Tt-p/2$. The informative interval becomes $[0,R]$ and the prior band becomes $[a,R-a]$. The scaled gap $Tg(t)$ is the difference of [two concave Bayes errors](../Rati/Learning/TwoStateRisk.lean) bounded between zero and $\min(s,R-s)$. If every binary task earns at most $B$, the gap is bounded by $B$ on the band and by $(1+2d)B$ at distance $d$ from it. A [chord inequality](../Rati/Math/TentChords.lean) shows that at any point in the band the highest chord can exceed $B$ by at most $a^2/[2(1+2a)]$. [The application](../Rati/Condensation/ParityPublicPremium.lean) treats chords with a nonpositive endpoint separately. Their positive contribution already fits a single binary test.

## From readouts to actual codes

The same [sharp limiting loss](CONDENSATION_FINITE.md#a-converse-for-growing-alphabets) holds for pairs of efficient codes even when their message alphabets grow or their lengths differ. At $p=1/5$, [two length-250,000 codes](CONDENSATION_FINITE.md) separate three-action and two-action decisions by at least $1/500$. They each predict either bit with accuracy between $70\%$ and $70.5\%$. At every sufficiently large length for a given price allowance, [other codes](CONDENSATION_EXACT.md#decisions-and-simulation-error) predict both bits at exactly $70\%$ and realize the exact gains above.

## Reproducing the checks

The [Lean examples](../examples/Condensation.lean) check both $p=1/5$ cases. The [calculator](../examples/parity_actions.py) takes two rows of rational probabilities for each readout. It uses the shifted coordinates above. The optional SciPy check optimizes over the four original states and enumerates every binary rule on the target alphabet up to swapping the action labels.

```sh
lake build Rati.Condensation.ParityPublicCompute examples.CondensationAudit
python3 -B examples/parity_actions.py
python3 -B examples/parity_actions.py --length 250000
python3 -B examples/parity_actions.py --lp
```

These scripts cross-check the formulas independently. Lean checks the mathematical results. The comparison does not give finite-length equality for arbitrary codebooks or describe joint tasks on several positions.
