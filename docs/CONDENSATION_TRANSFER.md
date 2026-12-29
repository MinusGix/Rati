# Can two scores certify every later decision?

Yes, for the [best public observation](CONDENSATION_DECISIONS.md) at the least limiting price of noisy parity. There is a smaller test if we already know the record is available at that price.

## Try it at 20% disagreement

Two fair bits $X,Y$ disagree with probability $p=1/5$. Give a scientist some observation $K$ about the pair. It might be a learned representation, a recorded conversation, or the entire shared message and a uniformly sampled index in an experiment on many independent pairs.

1. **Guess $X$.** The best rule must achieve at least 80% accuracy. Guessing $Y$ instead works equally well for this test.
2. **Choose from this table.** After seeing $K$, the best possible action rule must earn at most 0.70 in expectation. The columns are the actual states.

| Action | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| Pass | 7/8 | 0 | 0 | 7/8 |
| Bet against 00 | 0 | 0 | 0 | 1 |
| Bet against 11 | 1 | 0 | 0 | 0 |
| Bet on 01 | 3/4 | 1 | 0 | 3/4 |
| Bet on 10 | 3/4 | 0 | 1 | 3/4 |

The expected reward from always passing is $0.8(7/8)=0.70$. The second test asks whether anyone could exploit the record to beat it.

**If and only if both tests pass**, $K$ and the reference bit $B$ can reproduce each other by randomized rules, state by state. Every user can make the same decisions under any prior. There is no assumption on the number of output labels beyond finiteness. The test says nothing about the actual price paid to create $K$.

Two quick checks explain the two directions. A constant record passes the second test but predicts at chance. A record of the entire pair predicts perfectly but can earn 1 on the table. No other single fixed payoff table, even with more actions or another prior, can replace both tests among arbitrary finite experiments. See [why two tasks can be necessary](LEARNING_DECISION_TESTS.md#why-one-task-alone-fails-in-the-middle).

## The test at any noise

Take $0<p<1/2$, put $s=1-2p$ and $c=p/[2(1-p)]$. On agreement, $B$ copies the common bit with error $c$. On disagreement it is a fresh fair bit. Write $\pi$ for the true four-cell law and $V_u(K)$ for the best expected reward under $\pi$ for task $u$. In the table replace $7/8$ by $1-c$ and $3/4$ by $1-2c$.

Let $e$ be the best error on **one** of the original bits. Let $x$ be the advantage in the five-action task over always passing. Then [`Audit.exact`](../Rati/Condensation/ParityAudit.lean) says

$$
K\text{ and }B\text{ are equivalent}
\quad\Longleftrightarrow\quad e\le p\quad\text{and}\quad
x=V_{\rm table}(K)-(1-3p/2)=0.
$$

For a known channel, evaluate a task by taking, for each output $k$, the largest over actions $a$ of $\sum_z\pi(z)K(k\mid z)u(z,a)$ and summing over $k$. The table score needs an **upper** bound. A weak decoder that earns little on this task tells us very little. For the prediction score, exhibiting a successful decoder suffices.

Here is how the table probes the observation. For an event $E$ in its output space write $f_{ij}=\Pr(K\in E\mid X=i,Y=j)$. The two agreement rows prescribe the only possible probabilities of $E$ in a simulator from $B$. For $b=0,1$ they are
$$
g_b=\frac{(1-c)f_{bb}-c f_{1-b,1-b}}{1-2c}.
$$
Betting against $bb$ on $E$ and passing elsewhere improves the score by $-s g_b/2$. Betting on one disagreement $ij$ on $E$ improves it by $p[f_{ij}-(f_{00}+f_{11})/2]/2$. If no bet wins, both reconstructed probabilities are nonnegative and each disagreement row equals the required average. Use complements for the opposite inequality. Applying the reconstruction to individual labels gives one simulator for the entire record. [The payoff identities](../Rati/Condensation/ParityAuditTable.lean) and [quantitative reconstruction](../Rati/Condensation/ParityAuditPower.lean) also handle small positive scores.

## How much can a small excess hide?

Write $\delta(K,L)$ for the least worst-state error in simulating $L$ from $K$. It equals the [largest improvement](LEARNING_COMPARISON.md) from seeing $L$ instead, over all priors and finite tasks paying in $[0,1]$. At $p=1/5$, a score of **0.71** on the table allows at most **$7/90$** extra expected reward from $K$ over $B$. A record with just four outputs attains this upper bound. [The worked example](../examples/Condensation.lean) checks both statements.

In general put $b=p/(1-p)$, $g=e-p$ and
$$
F=\max\left\{\frac{2(2-b)}{1+2(2-b)},\ \frac{3b}{1+2b}\right\},\qquad C=\frac{2F}{p}.
$$
Then
$$
\delta(B,K)\le Cx,\qquad
\delta(K,B)\le\frac{2g+(3-p)Cx}{1-p}.
$$
The **first coefficient is best possible**, even for arbitrarily small positive excess. The first term in the maximum governs it up to $p=1/3$, and the second governs it above. This switch concerns the reliability of the table. The [mask threshold](PARITY_THRESHOLD.md) answers a different question. The second bound is conservative. Either score may be replaced by a valid one-sided bound, including the error of a particular predictor.

### Why the coefficient changes

For each output label, write $f$ for its column of conditional probabilities, $M=(f_{00}+f_{11})/2$ and $r$ for its excess over passing, multiplied by $2/p$. By the [column identities](../Rati/Condensation/ParityAuditRadius.lean), $r$ is the least nonnegative number such that
$$
b(M-r)\le f_{00},f_{11},\qquad f_{01},f_{10}\le M+r.
$$
The sum of these allowances is $2x/p$. We can **move the simulator's mean** towards both disagreement rows by giving each weight $h$ and leaving $1-2h$ on $M$. Clip the two candidate simulator rows about this new mean. Normalize one down and use its reflection as the other row. [PairedRows](../Rati/Learning/PairedRows.lean) and [ParityAuditFit](../Rati/Condensation/ParityAuditFit.lean) construct this decoder.

The two disagreement errors cost at most $1-h$ times the sum of allowances. The [agreement errors](../Rati/Condensation/ParityAuditBounds.lean) cost at most the larger of $2(2-b)h$ and $b(1+2h)$ times that sum. [Balance](../Rati/Condensation/ParityAuditBalance.lean) sets $h=1-F$. [Power](../Rati/Condensation/ParityAuditPower.lean) sums the row estimates.

For the reverse inequality set $a=2-b$ and take $0\le t\le(1-b)/(6-5b)$. The [four-output experiment](../Rati/Condensation/ParityAuditWitness.lean) is

| State | A | B | C | D |
|---|---:|---:|---:|---:|
| 00 | $bt$ | $bt$ | $1-2bt$ | 0 |
| 01 | 0 | $t$ | $1-3t$ | $2t$ |
| 10 | $t$ | 0 | $1-3t$ | $2t$ |
| 11 | $at$ | $at$ | $1-(6-2b)t$ | $2t$ |

Only output D can earn a positive gain over passing. Its contribution is $pt/2$. Let $H$ be any simulator's common law on the two disagreements and let $\eta$ be its worst row error. The zeros force $H(A),H(B)\le\eta$ and $bH(D)\le\eta$. State 11 on the event $\{A,B\}$ forces $2at\le(1+2a)\eta$. State 01 on $\{B,D\}$ forces $3bt\le(1+2b)\eta$. Thus **both** lower bounds hold for the same experiment. [Sharpness](../Rati/Condensation/ParityAuditSharp.lean) gives equality for every $x$ in the corresponding interval.

## When ordinary accuracy alone certifies transfer

Suppose $K$ is available at the least limiting price. Equivalently $K$ is a [randomized readout](CONDENSATION_EXPERIMENTS.md) of $B$. Now the table score is automatic. Both bits have the same best error $e$, with $p\le e\le1/2$. Put
$$
g=e-p,\qquad m=\frac{2s g}{s+2g}.
$$

The following bounds are **sharp**. The advantage refers to using $B$ instead of $K$ on the most favorable bounded task.

| Priors allowed for the subsequent task | Smallest possible advantage given $g$ | Largest possible advantage given $g$ |
|---|---:|---:|
| Actual source prior $\pi$ | $g$ | $m/\max(1,2-3p-2m)$ |
| Any prior on the pair | $g/(1-p)$ | $m/(1-p)$ |

Both extremes can be achieved with binary readouts. Flip $B$ symmetrically with probability $g/s$ for the lower endpoint. For the upper one, keep zero unchanged and flip a one with probability $2g/s$. The Lean statements are [`transfer` and `transfer_endpoints`](../Rati/Condensation/ParityPublicRecovery.lean) and [`source_transfer` and `source_endpoints`](../Rati/Condensation/ParityTransferPrior.lean).

At $p_\star\simeq0.158956$, one percentage point of extra error gives at most **1.31 percentage points** of lost expected reward at the source prior, or **2.31 points** over all priors. With no extra error, $K$ can do everything $B$ can. At intermediate accuracies, two readouts with the same error can still [differ on other tasks](CONDENSATION_ACTIONS.md).

To see the geometry, the extra error is $s$ times the error of inferring the fair bit $B$ from its readout. Give the two states of $B$ weights $t$ and $s-t$. The best weighted guessing error is a concave function of $t$, bounded above by $\min(t,s-t)$, with value $g$ at $s/2$. To the left of the midpoint it lies below the line through $(s/2,g)$ and $(s,0)$. That line hits the rising arm of the bound at $m$. Reflection handles the right half. The [weighted version](../Rati/Math/TentRecovery.lean) gives the tighter source-prior answer because each agreement row can carry only a limited amount of payoff.

## Actual finite codes and learning

At finite length, the record can contain information that $B$ cannot reproduce. For $\varepsilon\ge\delta(B,K)$, the [finite comparison](../Rati/Condensation/ParityTransferLimit.lean) gives
$$
(1-p)\delta(K,B)\le (1-p)\varepsilon+
\frac{2s(g+\varepsilon)}{s+2(g+\varepsilon)}.
$$
An upper bound on the error of a particular decoder can replace $e$. The [code theorem](../Rati/Condensation/ParityTransferCode.lean) supplies $\varepsilon=\sqrt{C_p(v-R)}$ when the actual price per pair is at most $v$ and $R$ is the least limiting price. The constant depends only on $p$. It is distinct from the explicit $C$ above. The theorem covers refinements that retain the original reports' mutual information, including independent private masks.

As the price approaches $R$, matching the reference's prediction error, matching its information at one full-support prior, and convergence in both simulation directions are equivalent. Observation alphabets may grow. This concerns decisions about **one independently sampled pair**. A guarantee about several positions together has its [own price](CONDENSATION_PRICES.md). These statements concern population values. For a test on fresh labelled draws, including a 20,000-draw example and the cost of repeated labels, see [validating a record](CONDENSATION_VALIDATION.md).
