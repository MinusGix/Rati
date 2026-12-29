# How much is a witness to disagreement worth?

A lab has pairs of fair bits that disagree with probability $0<p<1/2$. A future scientist wants to run a test on $N$ independent disagreement indicators. Only the public records of $M$ fresh pairs are available. Can the scientist make data suitable for **any** such test?

The goal is simulation of the joint law $\mathrm{Bernoulli}(p)^{\otimes N}$ to vanishing total variation, uniformly in $p$, as $N\to\infty$. The simulator may use randomness and read the whole archive at once. It need never identify which original pairs disagreed. At known $p$ it could just draw the sample. The same simulator has to work at every $p$.

| Fixed public encoder applied independently to each pair | Necessary and sufficient condition |
|---|---|
| Any [one-pair optimum](PARITY_SOLUTION.md), fitted once at any design noise | $M/N^2\to\infty$ |
| Gate with a mark on a fraction $\rho$ of disagreements, $0<\rho\le1/2$ | $\liminf M/N\ge1/\rho$ |

A single choice of $\rho$ makes the extra two-reader cost **arbitrarily small and positive**, simultaneously throughout the gate regime. It also preserves the original gate on every pair. For example, mark one disagreement in a hundred on average. Then 100 public records per output suffice asymptotically, while 99 fail. At the crossing the extra storage charge is at most $h(0.01p_\star)$, about 0.012 nats. Here $h$ is binary entropy in nats.

The quantifiers matter. Fix the tolerance, then the encoder, then let the sample sizes grow. There is no claim of a fixed linear rate working at all tolerances. The cost is the worst entropy excess for the two readers and their union. Both original readers still reconstruct their own reports exactly using their private files.

If the encoder can wait for the whole block, [save the total number of disagreements](PARITY_ARCHIVE.md). This supplies the entire experiment exactly from $N$ pairs with $N+1$ possible labels. That is a different permission from processing the pairs independently.

## Why all the one-pair optima need so much data

The [classification](../Rati/Condensation/ParityFrozenLabels.lean) covers arbitrary finite independent masks, finite extensions allowing hidden randomness and arbitrary finite shared alphabets. The observation maps are fixed across test noises. Every fitted record can be drawn from the **gate** $G$, which announces that both bits are one. So a lower bound for $G$ applies to every one of them.

The problem is visible even with a gate frequency estimate that is unbiased. A gate fires with probability $(1-p)/2$. Thus $1-2G$ has mean $p$, but takes a negative value. At $p$ near zero and $M$ of order $N^2$, the uncertainty of an average can still be of order $1/N$. This is the whole effect we need to detect.

Here is a test against **any** simulator. Fix $c\ge0$ and suppose $M\le cN^2$. Ask whether the requested data show at least one disagreement. At $p=1/(4N)$ the true probability is at least $3/16$. At $q=\epsilon/N$ it is at most $\epsilon$, for $0<\epsilon\le 1/4$. Write $P,Q$ for the corresponding gate laws. The [second moment](../Rati/Condensation/ParityFrozenDisagreement.lean) of the input likelihood ratio under the second law is

$$
\left(\sum_i P_i^2/Q_i\right)^M
=\left(1+\frac{(p-q)^2}{1-q^2}\right)^M\le e^c.
$$

If $g$ is the simulator's conditional probability of answering yes, then $0\le g\le1$. For every $s>0$,

$$
2s\,E_{P^M}g\le e^c+s^2 E_{Q^M}g.
$$

The [finite test](../Rati/Learning/RareOverlap.lean) takes $s=8e^c$ and $\epsilon=1/(256e^c)$. Matching both probabilities to error $\epsilon$ is impossible. This works even on a subsequence, without allowing $p=0$.

For sufficiency, every optimum has a real score of mean $p$. For ordered marks, let $Z$ indicate a second announcement and write $a,b$ for the two fitted rates. Use $1+(2Z-b)/(ab)$. Clip the sample average to $[0,1]$ and use it as the bias of $N$ fresh draws. The [joint error](../Rati/Learning/QuadraticSupply.lean) is at most $N$ times the expected absolute bias error, hence at most $C N/\sqrt M$ for a constant depending on the fixed encoder.

## Change the record in one place

Use independent private coins of bias $\rho$ at the labs. The joint encoder inspects the left coin. Add a mark if the bits disagree and this coin is heads. The gate and the mark can never both fire. The [three public probabilities](../Rati/Condensation/ParityFrozenMarked.lean) are

$$
 P(\text{gate})=(1-p)/2,\quad P(\text{mark})=\rho p,\quad
 P(\text{neither})=(1+p)/2-\rho p .
$$

A mark with weight $1/\rho$ estimates the disagreement probability. A gate with weight 2 estimates the agreement probability. Both scores are in $[0,1/\rho]$. The [binary conversion theorem](LEARNING_RARE_EVENTS.md) proves sufficiency up to and including equality. An intuitive way to use the labels is to count a mark as a disagreement and a gate as an agreement with probability $2\rho$. Keep nothing otherwise. This gives a randomly sized sample. At the limiting rate the proof also has to handle a shortfall in its size.

For necessity, disagreement can be as rare as we like. A feasible finite rate $r$ requires a nonnegative score bounded by $r$ with mean $p$ everywhere. Its values at gate and neither must vanish, since both labels have positive probability even in the limit $p\downarrow0$. Its value at a mark must therefore be $1/\rho$. Lean obtains the same conclusion using only the exact equations at $1/4$ and $1/8$.

## Which part of the record helps?

For **any** fixed label on the two reports, [tabulate two conditional laws](../Rati/Condensation/ParityFrozenConditional.lean). Call them $P$ on agreements and $Q$ on disagreements. The public law at noise $p$ is $(1-p)P+pQ$. The [general recovery theorem](LEARNING_BINARY_RECOVERY.md) asks for just two numbers. The first is the share of disagreements that issue a label impossible on an agreement. The second is the [survey link strength](SLT_LINKS.md), $\Delta(P,Q)/2$. The smaller gives the number of fresh samples per reading in the linear regime. If it vanishes and $P\ne Q$ we need $M/N^2\to\infty$. Equal rows make recovery impossible.

For $0<\rho<1$ the [two calculations](../Rati/Condensation/ParityFrozenMarkRate.lean) are

| Public record | Certificate probability | Strength | Required readings per output |
|---|---:|---:|---:|
| Gate and mark | $\rho$ | $1/(3-2\rho)$ | $\max\{1/\rho,3-2\rho\}$ |
| Mark alone | $\rho$ | $\rho/(2-\rho)$ | $2/\rho-1$ |

Keeping the gate cuts the price at $\rho=0.01$ from **199 to 100**. The record with both labels has a second threshold. Up to $\rho=1/2$ its hardest case is rare disagreement. Above that, noise near a fair coin sets the rate. At $\rho=3/4$, for instance, counting only the witnesses would suggest $4/3$ readings per output, but the correct requirement is $3/2$.
## What the original readers pay

[Refining a shared record](../Rati/Condensation/TwoReaderExtra.lean) can increase each of its three optimal charges by at most the increase in shared entropy. For the two individual charges use $H(S\mid X)=H(S)+H(X\mid S)-H(X)$. The union charge adds the two changes and subtracts the increase in $H(S)$. The mark adds at most its own entropy, $h(\rho p)$.

Throughout $0<p\le p_\star$, the gate is optimal. The [price of this refinement](../Rati/Condensation/ParityFrozenMarkCost.lean) above the optimum is strictly positive and at most $h(\rho p)$. Equality with the optimum would require the gate to reproduce the mark by itself, impossible for a nonnegative score. We have **an achievable price bound** and **the exact sample rate for this particular record**. The minimum price among all records at a prescribed sample rate remains open.

See the [worked examples](../examples/Condensation.lean) and the [overview](CONDENSATION_SYNTHESIS.md).

```sh
lake build Rati.Condensation.ParityFrozenMarkCost
lake build examples.Condensation examples.CondensationAudit
```
