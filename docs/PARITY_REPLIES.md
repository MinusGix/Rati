# What should the second reader say?

At 10% disagreement, **22 different transcript partitions** achieve the same minimum price. Some tell an observer more about the two hidden bits than others. Two even support exactly the same randomized decisions while allowing different deterministic predictions.

Take the [two-copy problem](PARITY_PUBLIC_MASKS.md#two-copies-of-the-same-binary-law). The bits $B,C$ are fair and disagree with probability $0<p<1/2$. Both readers get independent draws from the same binary law, independent of the bits. Choose its bias freely. Keep every public message. Each reader must still recover its own report using its private record. The observer sees only the transcript.

## The entire list

Write $q=\min(Q,b)$ for the [optimal rare-face probability](PARITY_PUBLIC_MASKS.md#three-competing-marks), $h$ for binary entropy and $p_C\approx0.09908884$ for the crossing $Q=b$. Choose a first speaker and a marked bit. The first question is always **did you see that bit and the rare face?**

* At $p\le p_C$, one optimum asks for the second bit on a miss and stops on a hit. Call this `full`.
* At $p\ge p_C$, ask the second reader the same question on a miss. On a hit, the first bit is already public. The second reader can use up to $h((1-p)q)$ nats of **conditional** entropy on that branch.

Both options are available at equality. For the second option, the table lists every possible answer on a hit. Agreement and disagreement refer to the two bits. The coin face in the table belongs to the second reader.

| Reply | What the observer learns on a hit | Conditional entropy | Last allowed noise |
|---|---|---:|---:|
| `stop` | Nothing further | $0$ | All |
| `both` | Whether the second reader also has the marked bit and rare face | $h((1-p)q)$ | All |
| `rare` | Whether disagreement occurs with the rare face | $h(pq)$ | All |
| `heavy` | Whether disagreement occurs with the common face | $h(p(1-q))$ | $p_H\approx0.14460460$ |
| `bit` | Whether the bits disagree | $h(p)$ | $p_B\approx0.13502175$ |
| `split` | Whether the bits disagree and, if so, which face occurred | $h(p)+p h(q)$ | $p_S\approx0.12172185$ |

**Why only these?** The opening exhausts the budget of the reader who hears it. [All further messages](../Rati/Condensation/ParityInteractiveCopiesExact.lean) can be represented by one answer depending on the opening and the second report. [The cost of an extra answer](../Rati/Condensation/ParityInteractiveExtra.lean) is its conditional entropy times the chance of reaching the branch. If the two agreeing reports have different labels, distinguishing them already uses the whole allowance. Otherwise the second speaker partitions three possibilities, giving five more choices. This [six-case argument](../Rati/Condensation/ParityInteractiveCopiesModes.lean) also rules out larger answer alphabets. Every optimal conversation, however long, [compresses to two messages](../Rati/Condensation/ParityInteractiveCopiesRecords.lean) with the very same partition. Every optimal private slot is determined by that reader's own report and the public record, even on an extension of the source.

Each cutoff is the unique equality between the entropy in the table and the allowance. For `bit` and `heavy` this simplifies to $p=(1-p)q$ and $p=q$, respectively. Lean proves [uniqueness and rational brackets](../Rati/Condensation/ParityInteractiveCopiesCutoffs.lean) and [which endpoint is included](../Rati/Condensation/ParityInteractiveCopiesPhase.lean). The decimal values here are rounded.

## How many different optima?

Count two transcripts as the same partition if they separate exactly the same pairs of worlds. To compare their information, average out the coins conditional on the hidden bits. Call two resulting experiments equivalent if each can simulate the other by stochastic postprocessing. A maximal class is one that no other optimum strictly improves in this order.

| Disagreement | Partitions | Experiment classes | Maximal classes |
|---|---:|---:|---:|
| $0<p<p_C$ | 4 | 4 | 4 |
| $p=p_C$ | 26 | 22 | 8 |
| $p_C<p\le p_S$ | 22 | 18 | 4 |
| $p_S<p\le p_B$ | 18 | 18 | 4 |
| $p_B<p\le p_H$ | 14 | 14 | 6 |
| $p_H<p<1/2$ | 10 | 10 | 6 |

The [partition count](../Rati/Condensation/ParityInteractiveCopiesCount.lean) includes both first speakers and both marked bits. Swapping speakers duplicates `both`. The [class count](../Rati/Condensation/ParityInteractiveCopiesProfiles.lean) also identifies `split` with `bit`. Losing `split` changes only the partition count. Losing `bit` increases the number of maximal classes because two incomparable replies become competitive.

The [complete comparison](../Rati/Condensation/ParityInteractiveCopiesBlackwell.lean) has a short test. To simulate a target, the source must mark the same bit.

* With the same speaker first, the source must give a full answer on a miss if the target does. On a hit it must offer at least as much information. Silence is weakest, `heavy` improves on `rare`, and `bit` and `split` can simulate all hit answers. `both` is incomparable with `rare` and `heavy`.
* With opposite speakers first, the source must be `both`, `bit` or `split` and the target must be `both` or `stop`.

These comparisons concern all decisions about the **bits**. A question about the coin faces can tell `split` and `bit` apart.

## A common prediction

An observer must give one binary guess, scored separately against both bits in speaking order. For `full` the [unique undominated error pair](../Rati/Condensation/ParityInteractiveCopiesPrediction.lean) is $(p-pq/2,pq/2)$. For all the other replies put
$$
e=\frac{1-(1-p)q(2-q)}2,\qquad \delta=\frac{pq}2,\qquad c=q\delta,\qquad d=(1-q)\delta.
$$
The undominated errors are exactly $(e+u,e-u)$. Each distinguished disagreement label lets the observer move its mass from one error to the other.

| Answer | Possible $u$ for a deterministic guess |
|---|---|
| `stop` or `both` | $0$ |
| `rare` | $0,c$ |
| `heavy` | $0,d$ |
| `bit` | $0,\delta$ |
| `split` | $0,c,d,\delta$ |

This explains why the timing of a choice matters. With a **fixed** transcript, [`split` satisfies some simultaneous error caps that `bit` cannot](../Rati/Condensation/ParityInteractiveCopiesChoice.lean). A randomized guess fills the interval from zero to the largest listed shift. If the **protocol** can be chosen after the error caps are announced, [the union](../Rati/Condensation/ParityInteractiveCopiesMixtures.lean) of `rare`, `heavy` and `bit` already gives every deterministic compromise in `split`. All three are available whenever `split` is.

The general [decision frontier](../Rati/Condensation/DecisionFrontier.lean) works for any family of binary targets. A cap vector is feasible when it lies above a frontier point. With [randomized guesses](../Rati/Condensation/RandomizedFrontier.lean), use the convex hull of the frontier.

## Committing before the task is known

Fix the first speaker, marked bit and repeat-on-miss rule, with $p\ge p_C$. Commit to **one** allowed hit answer. Later an observer chooses the best action for a task with any finite action set and rewards in $[0,1]$. Regret is the worst loss of expected reward against someone who could choose the answer after seeing the task. Both sides pay the optimum compression price. At $p_C$ this comparison keeps the repeat-on-miss rule, so `full` is outside the comparison.

| Noise | Best with unknown prior | Worst loss | Best for the noisy pair | Worst loss |
|---|---|---:|---|---:|
| $p_C\le p\le p_B$ | `bit` or available `split` | $0$ | Same | $0$ |
| $p_B<p\le p_H$ | `heavy` | $q^3/(1+q)$ | `heavy` | $pq^3/2$ |
| $p_H<p<1/2$ | `rare` or `both` | $q^2(1-q)/(2-q)$ | `rare` | $pq^2(1-q)/2$ |

The [unknown-prior result](../Rati/Condensation/ParityInteractiveCopiesMinimax.lean) allows every prior on the two bits at evaluation time. The [specified-prior result](../Rati/Condensation/ParityInteractiveCopiesPriorMinimax.lean) fixes that prior before the reply is chosen. In both cases the allowable replies still come from the original noisy source.

For any specified prior let $a,b$ be its **unconditional masses** of agreement and disagreement on the row where the first bit is the marked bit. If either is zero every allowed hit answer ties. Otherwise the first two recommendations stand and the middle loss is $q^2\min(a,bq)$. In the last phase mark the less likely state, `rare` for $b\le a$ and `both` for $a\le b$, with loss $q^2(1-q)\min(a,b)$. The noisy pair has $a=(1-p)/2$ and $b=p/2$.

The [comparison theorem](LEARNING_COMPARISON.md#one-binary-question) explains the calculation. A hit reveals the first bit. The reply then reveals the second bit or stays silent, with silence probabilities in agreement and disagreement order
$$
(1,1),\quad (1-q,1),\quad (1,1-q),\quad (1,q),\quad (0,0),\quad (0,0)
$$
in the order of the first table. Use the [loss formula](../Rati/Condensation/ParityInteractiveCopiesPenalty.lean) on these two states and multiply by $q$, the hit probability conditional on the marked bit. For a specified prior use the [weighted version](../Rati/Condensation/ParityInteractiveCopiesPrior.lean) with $a,b$ above.

## How much can the prior be wrong?

At $p=0.15$ a disagreement on the rare face is the unique safest reply for the stated law. How much uncertainty about the law should change that recommendation?

Keep the original compression problem. For evaluating future decisions only, allow priors of the form
$$
(1-c)\pi_p+c\,\nu,\qquad 0\le c\le1,
$$
where $\pi_p$ is the noisy-pair law and $\nu$ is an arbitrary distribution on all four bit pairs. At $c=0$ the observer knows the prior. At $c=1$ every prior is possible.

On the marked row the maximum total probability is $T=(1+c)/2$. The maximum possible disagreement mass is $D=(1-c)p/2+c$. Write $q$ for the optimal coin bias as before. The [same selection theorem](../Rati/Condensation/ParityInteractiveCopiesSelection.lean) gives the whole interpolation.

| Noise | Sharp worst loss | Safest reply |
|---|---:|---|
| $p_C\le p\le p_B$ | $0$ | `bit` or available `split` |
| $p_B<p\le p_H$ | $q^3\min\{T/(1+q),D\}$ | `heavy` |
| $p_H<p<1/2$ | $q^2(1-q)\min\{T/(2-q),D\}$ | `rare`, also `both` if $D\ge T/(2-q)$ |

In the last phase the condition for a tie is exactly $c\ge c_*(p)$ with
$$
c_*(p)=\frac{1-(2-q)p}{(2-q)(2-p)-1}.
$$
At 15% noise Lean [bounds the threshold](../Rati/Condensation/ParityInteractiveCopiesFractionExample.lean) between $0.29492467797745$ and $0.29492467797746$. Even 29% arbitrary mass leaves `rare` the unique safest answer. At 30% both marks are equally safe. Neither answer reveals the other's information.

This threshold [decreases strictly](../Rati/Condensation/ParityInteractiveCopiesFraction.lean) to zero as $p$ tends to $1/2$. Its supremum in the last phase is
$$
\frac{1-p_H}{3-p_H}\approx0.29957161.
$$
Every positive $c$ below this ceiling has a [unique crossing](../Rati/Condensation/ParityInteractiveCopiesTie.lean) in that phase. For larger $c$, including the ceiling, the two answers tie throughout. At $p_H$ itself `heavy` still fits and wins.

### Why two bounds suffice

Against a fixed alternative, the loss depends on how much prior mass can be assigned to each state while making silence ambiguous. For `rare`, an equal posterior after silence requires a disagreement share of $1/(2-q)$ on the marked row. If that share is reachable, total mass binds. Otherwise disagreement mass binds. This is the [binary interval comparison](LEARNING_COMPARISON.md#partial-information-about-the-prior).

The [general result](../Rati/Condensation/ParityInteractiveCopiesUncertain.lean) uses only the two bounds $T,D$ and the ability to realize every disagreement mass between $pT$ and $D$ at total mass $T$. The [contamination model](../Rati/Condensation/ParityInteractiveCopiesContamination.lean) has this property. Each pair of answers admits [one optimal simulator](../Rati/Condensation/ParityInteractiveCopiesSimulation.lean) for the entire family, even if the priors themselves form a nonconvex set. This says nothing about changing the underlying price, mask, or opening when the noise is uncertain.

## Choosing the reply by lottery

Allow an external public draw to select the reply. Keep the opening and the answer on a miss fixed. The prior and reward table are independent of the realized draw. The observer sees the draw before acting. Each selected conversation pays the optimum price. **The draw itself is free in this variant.** Sending a fresh coin in the original conversation would incur a charge.

Through $p_B$, [zero regret](../Rati/Condensation/ParityInteractiveCopiesLottery.lean) requires and suffices that all mass go to `bit` and the available `split`. After that, only two decisions matter. Take $X$ to be `heavy` while it fits, then `rare`. Let $Y$ be `both`. Write $a$ for the deterministic loss in the preceding table and put
$$
b_0=q^2\min\{T(1-q)/(2-q),D\},\qquad
b=\begin{cases}(1-q)b_0/q & p\le p_H,\\ b_0 & p>p_H.\end{cases}
$$
These are the [two directed losses](../Rati/Condensation/ParityInteractiveCopiesLossPair.lean) of $X$ against $Y$ and $Y$ against $X$. The [unique optimal lottery](../Rati/Condensation/ParityInteractiveCopiesLottery.lean) assigns probability $a/(a+b)$ to `both` and the remainder to $X$. Its worst loss is
$$
\frac{a}{2}\ \le\ \frac{ab}{a+b}\ <\ a.
$$
The draw is fair exactly when the deterministic choices tie. Then it halves the loss. At 15% disagreement, with the noisy-pair prior, choose `both` about 46.28% of the time. The worst loss drops from about $0.001238$ to $0.000665$. Allow 30% contamination and the optimal draw is fair.

## How many repetitions make a second reply useful?

Fix one task in advance of scoring, common to $n$ rounds. Commit to the whole sequence of replies before learning the task. Each round uses its own optimal conversation and the observer knows which one. Average the resulting decision values. This needs no public draw. It differs from [encoding the whole block together](CONDENSATION_BLOCKS.md).

After $p_B$, use `both` on $k$ rounds and the strongest disagreement mark on the others. With $a,b$ from the lottery calculation, the [exact worst loss](../Rati/Condensation/ParityInteractiveCopiesSchedule.lean) is $\max\{(1-k/n)a,kb/n\}$. No other schedule with $k$ uses of `both` improves on it. The [rounding rule](LEARNING_COMPARISON.md#rounding-a-lottery-to-a-schedule) gives
$$
k=\left\lfloor (n+1)\frac{a}{a+b}\right\rfloor.
$$
If the quantity inside the floor is integral, $k-1$ also works. The best loss is within a factor $1+1/n$ of the public lottery.

Even one use of `both` helps exactly when $n>b/a$. The [extreme values](../Rati/Condensation/ParityInteractiveCopiesRatios.lean) of the ratio for the prior ranges above are

| Noise | Noisy prior, largest ratio | All priors, smallest ratio |
|---|---:|---:|
| $p_B<p\le p_H$ | $(1-q)/q^2$ | $(1-q)^2(1+q)/((2-q)q^2)$ |
| $p_H<p<1/2$ | $1/(1-q)$ | $1$ |

At 14% noise the [shortest useful schedules](../Rati/Condensation/ParityInteractiveCopiesScheduleExample.lean) have 38 and 20 rounds, respectively. At 15% they both take only **two** rounds. In fact [two suffice](../Rati/Condensation/ParityInteractiveCopiesThreshold.lean) everywhere above $p_H$ for every prior range under consideration.

The hardest case is $p_H$ itself. Across all $p>p_B$, [41 rounds suffice](../Rati/Condensation/ParityInteractiveCopiesFixedSchedule.lean) even if the prior range is unknown at scheduling time. Use `both` once and the strongest available disagreement mark 40 times. No shorter schedule works uniformly. If the evaluation always ranges over all priors, the sharp uniform length [drops to 22](../Rati/Condensation/ParityInteractiveCopiesPeakSchedule.lean). The source noise, hence the optimal coin and the available replies, is known in both versions.

## What if the competitor can change the opening?

At 15% noise, with no prior information, `stop` is worse than `rare` if the rival must keep the opening. Allow the rival to choose either marked bit and either speaker. Now **all ten price-optimal transcript partitions have exactly the same worst loss**, about $0.109794$. Some of them are still strictly more informative than others.

This holds for **every noise strictly above $p_C$**. The [theorem](../Rati/Condensation/ParityInteractiveCopiesGlobalConversations.lean) covers all deterministic optimum conversations, arbitrary transcript alphabets and arbitrary finite turn counts. The rival may choose the best price-optimal conversation for the particular prior and task. The [worst rival](../Rati/Condensation/ParityInteractiveCopiesGlobalRival.lean) always keeps the same speaker order, marks the opposite bit and sends the strongest affordable disagreement flag.

Put $t=1-q$ and $s=1-t^2$. Every deterministic choice has the following worst loss with an unknown prior.

| Noise | Rival's answer on a hit | Worst loss |
|---|---|---:|
| $p_C<p\le p_B$ | `bit` | $qt$ |
| $p_B<p\le p_H$ | `heavy` | $qt^2(2+t)/(1+t+t^2)$ |
| $p_H<p<1/2$ | `rare` | $t^2s/(1+t^2)$ |

At $p_C$ the formula for `bit` holds on the repeat-on-miss menu. The comparison with `full` at the crossing and earlier noises is outside this theorem.

### Why silence can tie a better signal

The observer always knows whether **neither reader marked**. In the order of the rival's two bits, write 0 for a match with the rival's mark and 1 for a mismatch. Conditional on states $00,01,10,11$, the [probabilities of this event](../Rati/Condensation/ParityInteractiveCopiesGlobalRows.lean) are $1,t,t,t^2$. That single event suffices to [simulate any opposite opening](../Rati/Condensation/ParityInteractiveCopiesGlobalUpper.lean) within the stated error. A rival keeping the same marked bit can gain at most $5q/8$.

There are [two matching tests](../Rati/Condensation/ParityInteractiveCopiesGlobalLower.lean). One asks which of the two agreements occurred, with prior weights $t^2,1$ on $00,11$. The other adds weight $t$ on $01$. On the original opening, even a perfect answer on the hit branch cannot improve on always guessing $11$. The rival can gain
$$
\max\left\{\frac{t^2s}{1+t^2},\frac{t^2s+tqv}{1+t+t^2}\right\},
$$
where $v$ is the rival's chance of flagging disagreement given a hit and disagreement. Its best choices are $1,t,q$ in the three phases. The three-state test wins in the first two, the two-state test in the last.

This equality concerns worst loss over tasks. The [order of experiments](#how-many-different-optima) still detects strict improvements on individual tasks.

## When partial knowledge breaks the tie

Keep all price-optimal conversations available to the rival. Suppose $p>p_H$ and the evaluation prior is $(1-c)\pi_p+c\nu$, where $\pi_p$ is the original noisy-pair law and $\nu$ is arbitrary. The initial result is surprising. With $c=0$ all ten partitions tie. With $c=1$ all ten tie again. In between, **the four `rare` partitions can strictly beat the other six**.

For example, at $p=0.15$ the advantage starts just above **12.8577%** contamination, peaks at **19.0021%**, and falls to zero at complete uncertainty. At $c=0.25$ the worst loss is about $0.105229$ with `rare` and $0.105848$ with `stop` or `both`. The [worked example](../examples/Condensation.lean) proves the strict comparison. Lean also [encloses both turning points and the peak height](../Rati/Condensation/ParityInteractiveCopiesGlobalLateExample.lean).

Put $t=1-q$, $s=1-t^2$, $R=(1-p)s/2$ and $F=pt/2$. The [exact advantage](../Rati/Condensation/ParityInteractiveCopiesGlobalLateTriangle.lean) of `rare` over either other answer is
$$
\frac{q^2}{t(1+t^2)}
\min\{(1-c)F,\ \max\{0,c\,t^2-(1-c)R\}\}.
$$
It first becomes positive after $c_0=R/(R+t^2)$. Its [unique maximum](../Rati/Condensation/ParityInteractiveCopiesGlobalLatePeak.lean) is at $c_1=(R+F)/(R+F+t^2)$. A worst rival always keeps the speaker order and asks for `both` marks on the **opposite** bit. With no prior information the `rare` rival from the previous section is equally effective.

**Which rule to choose if you might face either kind of competitor?** The advantage starts strictly before the [fixed-opening tie](#how-much-can-the-prior-be-wrong), so $c_0<c_*(p)$ throughout this phase. For every $c<1$, `rare` is the [only reply that is minimax in both comparisons](../Rati/Condensation/ParityInteractiveCopiesGlobalLateOverlap.lean). At $c=1$ `both` joins it. This recommendation concerns deterministic replies.

### Where the three lines come from

The simulator sees whether neither reader marked. Let $x$ be the probability of imitating a nonempty answer after this event. Write $a=(1-c)(1-p)/2$, $b=(1-c)p/2$ and $\lambda=a-t^2(a+c)$. For $L(x)=a s+b q-\lambda x$ the exact worst loss is the **minimum** of these three numbers.

| Choice of $x$ | Loss | What sets the value of $x$ |
|---|---|---|
| $s/(1+t^2)$ | $L(x)$ for `rare`, $L(x)+b(q-tx)$ otherwise | The two agreement errors match |
| $q/t$ | $L(x)$ | A disagreement row receives the desired mass $q$ |
| $2tq$ | $L(x)+b(tx-q)$ | The two single marks both fill their capacity |

The [simulators](../Rati/Condensation/ParityInteractiveCopiesGlobalLateUpper.lean) cover every rival. The extra label in `rare` identifies one disagreement exactly. At the first choice of $x$ it can repair a deficit in that row without changing the other three. At the other two choices there is no deficit to repair. A matching [four-action decision](../Rati/Condensation/ParityInteractiveCopiesGlobalLateStakes.lean) puts the entire uncertain fraction on the agreement states. The [split between them](../Rati/Condensation/ParityInteractiveCopiesGlobalLateSplit.lean) makes a constant action optimal for the original conversation. This proves [attainment against arbitrary optimal transcripts](../Rati/Condensation/ParityInteractiveCopiesGlobalLateConversations.lean).

## Reproduce the checks

`lake build examples.CondensationAudit` checks the [worked examples](../examples/Condensation.lean) including 14% and 15% disagreement. `python3 -B examples/parity_public_masks.py` independently enumerates the optimal partitions and common guesses at sample laws and checks all schedule counts through 80 rounds. Add `--lp` with NumPy and SciPy installed to solve for the best stochastic conversions between the actual transcript channels. It also optimizes the reward table independently for a fixed opening and across all openings at eight contamination levels in the last phase. The numerical checks include both speaker orders, the cutoffs, priors with missing states and partial uncertainty at the predicted tie and tagged channels for three public draws per nondegenerate late case. The classifications and formulas above are Lean theorems.
